import Lean
import Rails.QuintCorrespondence

namespace Rails.QuintAst

open Lean

/-- The syntax needed to inspect generated Quint action dispatchers. Parser
    node IDs and type annotations are intentionally omitted. -/
inductive Expr where
  | name (value : String)
  | int (value : Nat)
  | app0 (opcode : String)
  | app1 (opcode : String) (first : Expr)
  | app2 (opcode : String) (first second : Expr)
  | app3 (opcode : String) (first second third : Expr)
  | lambda2 (first second : String) (body : Expr)
  | lambda3 (first second third : String) (body : Expr)
  deriving Repr, DecidableEq, BEq

def jsonString (json : Json) (field : String) : Option String :=
  (json.getObjValAs? String field).toOption

def jsonArray (json : Json) (field : String) : Option (Array Json) :=
  (json.getObjValAs? (Array Json) field).toOption

def jsonNat (json : Json) (field : String) : Option Nat :=
  (json.getObjValAs? Nat field).toOption

/-- Opcodes admitted by the finite RSpec/Rails Quint bridge. Keeping this gate
    in the decoder itself prevents callers from accidentally accepting an
    unknown operation before running the higher-level AST contract checks. -/
def supportedLeafOpcode (opcode : String) : Bool :=
  ["List", "Set", "actionAll", "actionAny", "and", "append", "approve", "assign",
    "createRequest", "denyApproval", "eq", "expect", "extractedApprove", "extractedCreateRequest", "iadd", "igt",
    "ilte", "imul", "in", "ite", "length", "neq", "not", "or", "reject",
    "rejectCreate", "retryApprove", "seedRequest", "size", "subseteq", "then", "union", "nth"].contains opcode

partial def parseExpr : Json → Option Expr
  | json => do
      let kind ← jsonString json "kind"
      match kind with
      | "name" => return .name (← jsonString json "name")
      | "int" => return .int (← jsonNat json "value")
      | "app" =>
          let opcode ← jsonString json "opcode"
          if !supportedLeafOpcode opcode then none else
          let arguments ← jsonArray json "args"
          let parsed ← arguments.toList.mapM parseExpr
          match parsed with
          | [] => return .app0 opcode
          | [first] => return .app1 opcode first
          | [first, second] => return .app2 opcode first second
          | [first, second, third] => return .app3 opcode first second third
          | _ => none
      | "lambda" =>
          let parameters ← jsonArray json "params"
          let names ← parameters.toList.mapM fun parameter => jsonString parameter "name"
          let expression ← (json.getObjVal? "expr").toOption
          let body ← parseExpr expression
          match names with
          | [first, second] => return .lambda2 first second body
          | [first, second, third] => return .lambda3 first second third body
          | _ => none
      | _ => none

def declarationsNamed (root : Json) (name : String) : Option (List Json) := do
  let modules ← jsonArray root "modules"
  let declarations ← modules.toList.mapM fun module => jsonArray module "declarations"
  pure <| declarations.flatMap Array.toList |>.filter fun declaration =>
    jsonString declaration "name" == some name

def uniqueActionDeclaration (root : Json) (name : String) : Option Json := do
  let declarations ← declarationsNamed root name
  match declarations with
  | [declaration] =>
      guard (jsonString declaration "kind" == some "def")
      guard (jsonString declaration "qualifier" == some "action")
      pure declaration
  | _ => none

def actionExpression (root : Json) (name : String) : Option Expr := do
  let declaration ← uniqueActionDeclaration root name
  let expression ← (declaration.getObjVal? "expr").toOption
  parseExpr expression

mutual
  /-- Lossless enough expression tree for checking action guards, updates,
      history appends, and effect expressions from Quint's parsed JSON. -/
  inductive RawExpr where
    | name (value : String)
    | constant (value : String)
    | string (value : String)
    | integer (value : Nat)
    | boolean (value : Bool)
    | app (opcode : String) (arguments : RawExprList)
    | lambda (parameters : List String) (body : RawExpr)

  inductive RawExprList where
    | nil
    | cons (head : RawExpr) (tail : RawExprList)
end

deriving instance Repr, DecidableEq, BEq for RawExpr, RawExprList

def RawExprList.ofList : List RawExpr → RawExprList
  | [] => .nil
  | head :: tail => .cons head (RawExprList.ofList tail)

def rawExprDecodeFuelBound : Nat := 4096

def parseRawApp (opcode : String) (arguments : Array Json)
    (parseChild : Json → Option RawExpr) : Option RawExpr :=
  if !supportedLeafOpcode opcode then none
  else do
    let children ← arguments.toList.mapM parseChild
    pure (.app opcode (RawExprList.ofList children))

theorem parseRawApp_rejects_unknown_opcode (opcode : String) (arguments : Array Json)
    (parseChild : Json → Option RawExpr)
    (hUnsupported : supportedLeafOpcode opcode = false) :
    parseRawApp opcode arguments parseChild = none := by
  simp [parseRawApp, hUnsupported]

def parseRawExprFuel : Nat → Json → Option RawExpr
  | 0, _ => none
  | fuel + 1, json => do
      let kind ← jsonString json "kind"
      match kind with
      | "name" => return .name (← jsonString json "name")
      | "const" => return .constant (← jsonString json "name")
      | "str" => return .string (← jsonString json "value")
      | "int" => return .integer (← jsonNat json "value")
      | "bool" => return .boolean (← (json.getObjValAs? Bool "value").toOption)
      | "app" =>
          let opcode ← jsonString json "opcode"
          let arguments ← jsonArray json "args"
          parseRawApp opcode arguments (parseRawExprFuel fuel)
      | "lambda" =>
          let parameters ← jsonArray json "params"
          let names ← parameters.toList.mapM fun parameter => jsonString parameter "name"
          let expression ← (json.getObjVal? "expr").toOption
          return .lambda names (← parseRawExprFuel fuel expression)
      | _ => none

theorem parseRawExprFuel_rejects_unknown_opcode (fuel : Nat) (json : Json)
    (opcode : String) (arguments : Array Json)
    (hKind : jsonString json "kind" = some "app")
    (hOpcode : jsonString json "opcode" = some opcode)
    (hArguments : jsonArray json "args" = some arguments)
    (hUnsupported : supportedLeafOpcode opcode = false) :
    parseRawExprFuel (fuel + 1) json = none := by
  simp [parseRawExprFuel, hKind, hOpcode, hArguments, parseRawApp, hUnsupported]

@[simp] theorem parseRawExprFuel_zero (json : Json) :
    parseRawExprFuel 0 json = none := rfl

/-- The finite RSpec/Rails bridge accepts JSON expression trees up to this
    nesting bound. The decoder is structurally recursive in its fuel and
    returns `none` at the limit, including for malformed or over-deep input. -/
def parseRawExpr (json : Json) : Option RawExpr :=
  parseRawExprFuel rawExprDecodeFuelBound json

def actionRawExpression (root : Json) (name : String) : Option RawExpr := do
  let declaration ← uniqueActionDeclaration root name
  let expression ← (declaration.getObjVal? "expr").toOption
  parseRawExpr expression

mutual
  partial def rawContains (expression target : RawExpr) : Bool :=
    if decide (expression = target) then true else
      match expression with
      | .app _ arguments => rawArgsContain arguments target
      | .lambda _ body => rawContains body target
      | _ => false

  partial def rawArgsContain (arguments : RawExprList) (target : RawExpr) : Bool :=
    match arguments with
    | .nil => false
    | .cons head tail => rawContains head target || rawArgsContain tail target
end

def combineActionGuardPaths (left right : List (List RawExpr)) : List (List RawExpr) :=
  left.flatMap fun leftPath => right.map fun rightPath => leftPath ++ rightPath

/-- Combine path-indexed assignment summaries from the components of
    `actionAll`, preserving both evaluation order and branch association. -/
def combineActionPathAssignments
    (left right : List (List RawExpr × List (String × RawExpr))) :
    List (List RawExpr × List (String × RawExpr)) :=
  left.flatMap fun (leftPath, leftAssignments) =>
    right.map fun (rightPath, rightAssignments) =>
      (leftPath ++ rightPath, leftAssignments ++ rightAssignments)

mutual
  /-- Fuel-bounded, total form of `rawActionPathAssignmentsFuel`. -/
  def rawActionPathAssignmentsFuel : Nat → RawExpr →
      List (List RawExpr × List (String × RawExpr))
    | 0, _ => []
    | fuel + 1, .lambda _ body => rawActionPathAssignmentsFuel fuel body
    | fuel + 1, .app "actionAll" arguments =>
        rawArgsActionPathAssignmentsFuel (fuel + 1) arguments
    | fuel + 1, .app "ite" (.cons condition (.cons yes (.cons no .nil))) =>
        ((rawActionPathAssignmentsFuel fuel yes).map fun (path, assignments) =>
          (condition :: path, assignments)) ++
        ((rawActionPathAssignmentsFuel fuel no).map fun (path, assignments) =>
          (.app "not" (.cons condition .nil) :: path, assignments))
    | _ + 1, .app "ite" _ => []
    | _ + 1, .app "assign" (.cons (.name field) (.cons value .nil)) =>
        [([], [(field, value)])]
    | _ + 1, .app "assign" _ => []
    | _ + 1, guard => [([guard], [])]

  def rawArgsActionPathAssignmentsFuel : Nat → RawExprList →
      List (List RawExpr × List (String × RawExpr))
    | 0, _ => []
    | _ + 1, .nil => [([], [])]
    | fuel + 1, .cons head tail =>
        combineActionPathAssignments (rawActionPathAssignmentsFuel fuel head)
          (rawArgsActionPathAssignmentsFuel (fuel + 1) tail)
end

/-- Enumerate paths and branch-local assignments with the same expression
    nesting limit enforced by the JSON decoder; argument-list width remains
    structurally traversed and does not consume depth fuel. -/
def rawActionPathAssignments (expression : RawExpr) :=
  rawActionPathAssignmentsFuel rawExprDecodeFuelBound expression

def rawPathAssignmentExpr (assignment : String × RawExpr) : RawExpr :=
  .app "assign" (.cons (.name assignment.1) (.cons assignment.2 .nil))

/-- A literal `actionAll` list containing assignments has one empty-guard path
    whose writes are exactly the source list, in order. The fuel remains
    available independently for every element because list width is structural. -/
theorem rawArgsActionPathAssignmentsFuel_literalAssignments (fuel : Nat)
    (assignments : List (String × RawExpr)) :
    rawArgsActionPathAssignmentsFuel (fuel + 2)
      (RawExprList.ofList (assignments.map rawPathAssignmentExpr)) =
      [([], assignments)] := by
  induction assignments with
  | nil => simp [rawArgsActionPathAssignmentsFuel, RawExprList.ofList]
  | cons head tail ih =>
      rcases head with ⟨field, value⟩
      simp [rawArgsActionPathAssignmentsFuel, rawActionPathAssignmentsFuel,
        rawPathAssignmentExpr, RawExprList.ofList, combineActionPathAssignments, ih]

/-- Nest an action inside singleton `actionAll` nodes. This helper is also
    used to state a fuel-bound regression for arbitrarily deep control trees. -/
def nestRawActionAll : Nat → RawExpr → RawExpr
  | 0, expression => expression
  | depth + 1, expression =>
      .app "actionAll" (.cons (nestRawActionAll depth expression) .nil)

/-- Unlike the previous double-decrement behavior, each singleton `actionAll`
    consumes exactly one level of expression fuel. At depth `depth`, the
    assignment remains present in the extracted path and write summary. -/
theorem rawActionPathAssignmentsFuel_nested_actionAll_assign
    (depth : Nat) (field : String) (rhs : RawExpr) :
    rawActionPathAssignmentsFuel (depth + 1)
      (nestRawActionAll depth
        (.app "assign" (.cons (.name field) (.cons rhs .nil)))) =
      [([], [(field, rhs)])] := by
  induction depth with
  | zero =>
      simp [rawActionPathAssignmentsFuel, nestRawActionAll]
  | succ depth ih =>
      simpa [nestRawActionAll, rawActionPathAssignmentsFuel,
        combineActionPathAssignments,
        rawArgsActionPathAssignmentsFuel] using ih

/- Guard paths are a projection of the single path-and-write enumerator. This
   keeps the branch order and path grouping shared by both AST contracts. -/
def rawActionGuardPaths (expression : RawExpr) : List (List RawExpr) :=
  (rawActionPathAssignments expression).map Prod.fst

def rawArgsActionGuardPaths (arguments : RawExprList) : List (List RawExpr) :=
  (rawArgsActionPathAssignmentsFuel rawExprDecodeFuelBound arguments).map Prod.fst

theorem rawActionPathAssignments_guard_projection (expression : RawExpr) :
    (rawActionPathAssignments expression).map Prod.fst = rawActionGuardPaths expression := by
  rfl

theorem rawArgsActionPathAssignments_guard_projection (arguments : RawExprList) :
    (rawArgsActionPathAssignmentsFuel rawExprDecodeFuelBound arguments).map Prod.fst =
      rawArgsActionGuardPaths arguments := by
  rfl

mutual
  partial def rawAssignmentsWellFormed : RawExpr → Bool
    | .app "assign" arguments =>
        match arguments with
        | .cons (.name _) (.cons value .nil) => rawAssignmentsWellFormed value
        | _ => false
    | .app _ arguments => rawArgsAssignmentsWellFormed arguments
    | .lambda _ body => rawAssignmentsWellFormed body
    | _ => true

  partial def rawArgsAssignmentsWellFormed : RawExprList → Bool
    | .nil => true
    | .cons head tail => rawAssignmentsWellFormed head && rawArgsAssignmentsWellFormed tail
end

mutual
  def rawAssignmentsFuel : Nat → RawExpr → List (String × RawExpr)
    | 0, _ => []
    | fuel + 1, .app "assign" arguments =>
        match arguments with
        | .cons (.name field) (.cons value .nil) =>
            (field, value) :: rawArgsAssignmentsFuel (fuel + 1) arguments
        | _ => rawArgsAssignmentsFuel (fuel + 1) arguments
    | fuel + 1, .app _ arguments => rawArgsAssignmentsFuel (fuel + 1) arguments
    | fuel + 1, .lambda _ body => rawAssignmentsFuel fuel body
    | _ + 1, _ => []

  def rawArgsAssignmentsFuel : Nat → RawExprList → List (String × RawExpr)
    | 0, _ => []
    | _ + 1, .nil => []
    | fuel + 1, .cons head tail =>
        rawAssignmentsFuel fuel head ++ rawArgsAssignmentsFuel (fuel + 1) tail
end

/-- Static assignment extraction is now total and uses the same nesting limit
    as the JSON decoder. Argument-list width does not consume expression fuel. -/
def rawAssignments (expression : RawExpr) : List (String × RawExpr) :=
  rawAssignmentsFuel rawExprDecodeFuelBound expression

def rawExprListValues : RawExprList → List RawExpr
  | .nil => []
  | .cons head tail => head :: rawExprListValues tail

def emptyRawList : RawExpr := .app "List" .nil
def emptyRawSet : RawExpr := .app "Set" .nil

def expectedInitialAssignments : List (String × RawExpr) := [
  ("used", .integer 0), ("lastStatus", .integer 200), ("approved", emptyRawSet),
  ("approverFirst", .name "owner"), ("approverSecond", .name "owner"),
  ("trace", emptyRawList), ("actorTrace", emptyRawList), ("dayTrace", emptyRawList),
  ("statusHistory", emptyRawList), ("usedHistory", emptyRawList),
  ("actorHistory", emptyRawList), ("requestHistory", emptyRawList),
  ("transactionDepth", .integer 0), ("requestRows", emptyRawSet),
  ("requestKeyFirst", .string ""), ("requestKeySecond", .string ""),
  ("effectTrace", emptyRawList), ("operationHistory", emptyRawList),
  ("operationRequestHistory", emptyRawList), ("operationActorHistory", emptyRawList),
  ("operationDayHistory", emptyRawList)
]

def initialStateRecognized (root : Json) : Bool :=
  match actionRawExpression root "init" with
  | some expression => rawAssignments expression == expectedInitialAssignments
  | none => false

def expectedStepActions : List RawExpr := [
  .app "approve" (.ofList [.name "manager", .name "first"]),
  .app "reject" (.ofList [.name "manager", .name "first"]),
  .app "retryApprove" (.ofList [.name "manager", .name "first"]),
  .app "denyApproval" (.ofList [.name "peer", .name "first"]),
  .app "approve" (.ofList [.name "manager", .name "second"]),
  .app "reject" (.ofList [.name "manager", .name "second"]),
  .app "retryApprove" (.ofList [.name "manager", .name "second"]),
  .app "denyApproval" (.ofList [.name "peer", .name "second"]),
  .app "extractedCreateRequest" (.ofList [.name "first", .name "owner",
    .string "model-key-first"]),
  .app "extractedCreateRequest" (.ofList [.name "second", .name "owner",
    .string "model-key-second"])
]

def stepActionsRecognized (root : Json) : Bool :=
  match actionRawExpression root "step" with
  | some (.app "actionAny" arguments) => rawExprListValues arguments == expectedStepActions
  | _ => false

def rawAssignmentTargets (expression : RawExpr) : List String :=
  (rawAssignments expression).map Prod.fst

mutual
  /-- Extract the complete ordered predicate sequence from the generated
      actionAll/ite skeleton. Assignment values are intentionally opaque here;
      their exact ordered projection is checked separately. -/
  partial def rawActionGuards : RawExpr → List RawExpr
    | .lambda _ body => rawActionGuards body
    | .app "actionAll" arguments => rawArgsActionGuards arguments
    | .app "ite" arguments =>
        match arguments with
        | .cons condition (.cons yes (.cons no .nil)) =>
            condition :: (rawActionGuards yes ++ rawActionGuards no)
        | _ => []
    | _ => []

  partial def rawArgsActionGuards : RawExprList → List RawExpr
    | .nil => []
    | .cons (.app "assign" _) tail => rawArgsActionGuards tail
    | .cons (.app "ite" arguments) tail =>
        let nested := match arguments with
          | .cons condition (.cons yes (.cons no .nil)) =>
              condition :: (rawActionGuards yes ++ rawActionGuards no)
          | _ => []
        nested ++ rawArgsActionGuards tail
    | .cons (.app "actionAll" nestedArgs) tail =>
        rawArgsActionGuards nestedArgs ++ rawArgsActionGuards tail
    | .cons expression tail => expression :: rawArgsActionGuards tail
end

def businessStateField (field : String) : Bool :=
  ["used", "lastStatus", "approved", "requestRows", "approverFirst", "approverSecond",
    "requestKeyFirst", "requestKeySecond", "transactionDepth", "effectTrace"].contains field

def projectBusinessAssignments (expression : RawExpr) : List (String × RawExpr) :=
  (rawAssignments expression).filter fun (field, _) => businessStateField field

def historyStateFields : List String :=
  ["trace", "actorTrace", "dayTrace", "statusHistory", "usedHistory", "actorHistory",
    "requestHistory", "operationHistory", "operationRequestHistory", "operationActorHistory",
    "operationDayHistory"]

def historyStateField (field : String) : Bool :=
  ["trace", "actorTrace", "dayTrace", "statusHistory", "usedHistory", "actorHistory",
    "requestHistory", "operationHistory", "operationRequestHistory", "operationActorHistory",
    "operationDayHistory"].contains field

def historyCounterPairs : List (String × String) :=
  historyStateFields.map fun field => (field, field ++ "Count")

def historyCounterField (field : String) : Option String :=
  if historyStateField field then some (field ++ "Count") else none

def rawAssignmentField? : RawExpr → Option String
  | .app "assign" (.cons (.name field) (.cons _ .nil)) => some field
  | _ => none

mutual
  /-- Reconstruct the expected proof-model AST from a full-model expression.
      History list writes become count writes; effect-trace writes disappear.
      Any history update outside the admitted append/reset/identity forms is
      rejected instead of approximated. -/
  def projectProofExprFuel : Nat → RawExpr → Option RawExpr
    | 0, _ => none
    | _ + 1, .name field =>
        if field == "effectTrace" then none
        else some (.name ((historyCounterField field).getD field))
    | _ + 1, .constant field => some (.constant field)
    | _ + 1, .string value => some (.string value)
    | _ + 1, .integer value => some (.integer value)
    | _ + 1, .boolean value => some (.boolean value)
    | fuel + 1, .lambda parameters body => do
        pure (.lambda parameters (← projectProofExprFuel fuel body))
    | fuel + 1, .app "actionAll" arguments => do
        pure (.app "actionAll" (← projectProofActionArgsFuel fuel arguments))
    | fuel + 1, .app "assign" (.cons (.name field) (.cons value .nil)) => do
        if field == "effectTrace" then none else
        match historyCounterField field with
        | none =>
            pure (.app "assign" (.cons (.name field) (.cons
              (← projectProofExprFuel fuel value) .nil)))
        | some counter =>
            let projectedValue ← match value with
              | .app "append" (.cons (.name source) (.cons _ .nil)) =>
                  if source == field then
                    pure (.app "iadd" (.cons (.name counter)
                      (.cons (.integer 1) .nil)))
                  else none
              | .app "List" .nil => pure (.integer 0)
              | .name source => if source == field then pure (.name counter) else none
              | _ => none
            pure (.app "assign" (.cons (.name counter) (.cons projectedValue .nil)))
    | _ + 1, .app "assign" _ => none
    | _ + 1, .app "length" (.cons (.name field) .nil) =>
        match historyCounterField field with
        | some counter => some (.name counter)
        | none => some (.app "length" (.cons (.name field) .nil))
    | fuel + 1, .app opcode arguments => do
        pure (.app opcode (← projectProofExprArgsFuel fuel arguments))

  def projectProofExprArgsFuel : Nat → RawExprList → Option RawExprList
    | 0, _ => none
    | _ + 1, .nil => some .nil
    | fuel + 1, .cons head tail => do
        pure (.cons (← projectProofExprFuel fuel head)
          (← projectProofExprArgsFuel (fuel + 1) tail))

  def projectProofActionArgsFuel : Nat → RawExprList → Option RawExprList
    | 0, _ => none
    | _ + 1, .nil => some .nil
    | fuel + 1, .cons head tail => do
        if rawAssignmentField? head == some "effectTrace" then
          projectProofActionArgsFuel (fuel + 1) tail
        else
          pure (.cons (← projectProofExprFuel fuel head)
            (← projectProofActionArgsFuel (fuel + 1) tail))
end

def projectProofExpr (expression : RawExpr) : Option RawExpr :=
  projectProofExprFuel rawExprDecodeFuelBound expression

def declarationsWithQualifier (root : Json) (qualifier : String) : Option (List Json) := do
  let modules ← jsonArray root "modules"
  let declarations ← modules.toList.mapM fun module => jsonArray module "declarations"
  pure <| declarations.flatMap Array.toList |>.filter fun declaration =>
    jsonString declaration "qualifier" == some qualifier

def variableNames (root : Json) : Option (List String) := do
  let modules ← jsonArray root "modules"
  let declarations ← modules.toList.mapM fun module => jsonArray module "declarations"
  pure <| declarations.flatMap Array.toList |>.filterMap fun declaration =>
    if jsonString declaration "kind" == some "var" then
      jsonString declaration "name"
    else none

def runCallChainRecognized : RawExpr → Bool
  | .name "init" => true
  | .app "then" (.cons prior (.cons operation .nil)) =>
      runCallChainRecognized prior && match operation with
        | .app "extractedApprove" (.cons _ (.cons _ .nil)) => true
        | .app "extractedCreateRequest" (.cons _ (.cons _ (.cons _ .nil))) => true
        | .app "seedRequest" (.cons _ (.cons _ (.cons _ .nil))) => true
        | _ => false
  | _ => false

def generatedScenarioRunRecognized (root : Json) : Bool :=
  match declarationsWithQualifier root "run" with
  | some [declaration] =>
      jsonString declaration "name" == some "extractedScenario1Test" &&
      match (declaration.getObjVal? "expr").toOption.bind parseRawExpr with
      | some (.app "expect" (.cons runExpression (.cons _ .nil))) =>
          runCallChainRecognized runExpression
      | _ => false
  | _ => false

inductive RawType where
  | boolean
  | integer
  | string
  | constant (name : String)
  | list (element : RawType)
  | set (element : RawType)
  | map (key value : RawType)
  deriving Repr, DecidableEq

def rawTypeDecodeFuelBound : Nat := 256

def parseRawTypeFuel : Nat → Json → Option RawType
  | 0, _ => none
  | fuel + 1, json => do
      let kind ← jsonString json "kind"
      match kind with
      | "bool" => some .boolean
      | "int" => some .integer
      | "str" => some .string
      | "const" => return .constant (← jsonString json "name")
      | "list" => return .list (← parseRawTypeFuel fuel (← (json.getObjVal? "elem").toOption))
      | "set" => return .set (← parseRawTypeFuel fuel (← (json.getObjVal? "elem").toOption))
      | "map" =>
          return .map
            (← parseRawTypeFuel fuel (← (json.getObjVal? "key").toOption))
            (← parseRawTypeFuel fuel (← (json.getObjVal? "value").toOption))
      | _ => none

def parseRawType (json : Json) : Option RawType :=
  parseRawTypeFuel rawTypeDecodeFuelBound json

def variableType? (root : Json) (name : String) : Option RawType := do
  let modules ← jsonArray root "modules"
  modules.toList.findSome? fun module => do
    let declarations ← jsonArray module "declarations"
    declarations.toList.findSome? fun declaration => do
      guard (jsonString declaration "kind" == some "var")
      guard (jsonString declaration "name" == some name)
      parseRawType (← (declaration.getObjVal? "typeAnnotation").toOption)

def projectedVariableNames (names : List String) : List String :=
  names.filterMap fun name =>
    if name == "effectTrace" then none
    else some ((historyCounterField name).getD name)

def variableHasIntType (root : Json) (name : String) : Bool :=
  match jsonArray root "modules" with
  | none => false
  | some modules => modules.toList.any fun module =>
      match jsonArray module "declarations" with
      | none => false
      | some declarations => declarations.toList.any fun declaration =>
          if jsonString declaration "kind" != some "var" ||
              jsonString declaration "name" != some name then false
          else
            match (declaration.getObjVal? "typeAnnotation").toOption with
            | none => false
            | some annotation => jsonString annotation "kind" == some "int"

def proofActionExpressionsMatch (source projection : Json) : Bool :=
  match declarationsWithQualifier source "action",
      declarationsWithQualifier projection "action" with
  | some sourceActions, some projectedActions =>
      let sourceNames := sourceActions.filterMap fun declaration => jsonString declaration "name"
      let projectedNames := projectedActions.filterMap fun declaration => jsonString declaration "name"
      let actionNamesMatch := sourceNames.mergeSort == projectedNames.mergeSort
      let actionBodiesMatch := sourceNames.all fun name =>
        match actionRawExpression source name, actionRawExpression projection name with
        | some sourceExpression, some projectedExpression =>
            projectProofExpr sourceExpression == some projectedExpression
        | _, _ => false
      actionNamesMatch && actionBodiesMatch
  | _, _ => false

def proofInvariantRawExpression (root : Json) (name : String) : Option RawExpr := do
  let declarations ← declarationsWithQualifier root "invariant"
  let matchingDeclarations := declarations.filter fun declaration =>
    jsonString declaration "name" == some name &&
      jsonString declaration "kind" == some "def"
  let declaration ← match matchingDeclarations with
    | [declaration] => some declaration
    | _ => none
  let expression ← (declaration.getObjVal? "expr").toOption
  parseRawExpr expression

def proofInvariantExpressionsMatch (source projection : Json) : Bool :=
  match declarationsWithQualifier source "invariant",
      declarationsWithQualifier projection "invariant" with
  | some sourceInvariants, some projectedInvariants =>
      let sourceNames := sourceInvariants.filterMap fun declaration => jsonString declaration "name"
      let projectedNames := projectedInvariants.filterMap fun declaration => jsonString declaration "name"
      let invariantNamesMatch := sourceNames.mergeSort == projectedNames.mergeSort
      let invariantBodiesMatch := sourceNames.all fun name =>
        match proofInvariantRawExpression source name,
            proofInvariantRawExpression projection name with
        | some sourceExpression, some projectedExpression =>
            projectProofExpr sourceExpression == some projectedExpression
        | _, _ => false
      invariantNamesMatch && invariantBodiesMatch
  | _, _ => false

def proofStateVariablesMatch (source projection : Json) : Bool :=
  match variableNames source, variableNames projection with
  | some sourceNames, some projectedNames =>
      (projectedVariableNames sourceNames).mergeSort == projectedNames.mergeSort &&
      historyCounterField "trace" == some "traceCount" &&
      historyCounterField "operationDayHistory" == some "operationDayHistoryCount" &&
      (sourceNames.filterMap historyCounterField).all (variableHasIntType projection) &&
      (sourceNames.all fun name =>
        if name == "effectTrace" then true
        else
          match variableType? source name, variableType? projection
              ((historyCounterField name).getD name) with
          | some sourceType, some projectedType =>
              if historyStateField name then projectedType == .integer
              else projectedType == sourceType
          | _, _ => false) &&
      !(projectedNames.contains "effectTrace") &&
      (projectedNames.contains "traceCount") &&
      (projectedNames.contains "operationDayHistoryCount")
  | _, _ => false

def proofProjectionMatches (source projection : Json) : Bool :=
  proofActionExpressionsMatch source projection &&
    proofInvariantExpressionsMatch source projection &&
    proofStateVariablesMatch source projection

theorem proofProjectionMatches_has_exact_action_reconstruction
    (source projection : Json) (h : proofProjectionMatches source projection = true) :
    proofActionExpressionsMatch source projection = true := by
  simp only [proofProjectionMatches, Bool.and_eq_true] at h
  exact h.1.1

theorem proofProjectionMatches_has_exact_invariant_reconstruction
    (source projection : Json) (h : proofProjectionMatches source projection = true) :
    proofInvariantExpressionsMatch source projection = true := by
  simp only [proofProjectionMatches, Bool.and_eq_true] at h
  exact h.1.2

theorem proofProjectionMatches_has_exact_state_variable_projection
    (source projection : Json) (h : proofProjectionMatches source projection = true) :
    proofStateVariablesMatch source projection = true := by
  simp only [proofProjectionMatches, Bool.and_eq_true] at h
  exact h.2

/-- Combined evidence that an accepted generated proof projection has exactly
    the action bodies, invariants, and state-variable map reconstructed from
    the full model. This packages the three independent AST checks so callers
    can carry the concrete parser result into later semantic arguments. -/
theorem proofProjectionMatches_sound (source projection : Json)
    (h : proofProjectionMatches source projection = true) :
    proofActionExpressionsMatch source projection = true ∧
    proofInvariantExpressionsMatch source projection = true ∧
    proofStateVariablesMatch source projection = true := by
  exact ⟨proofProjectionMatches_has_exact_action_reconstruction source projection h,
    proofProjectionMatches_has_exact_invariant_reconstruction source projection h,
    proofProjectionMatches_has_exact_state_variable_projection source projection h⟩

def projectHistoryAssignments (expression : RawExpr) : List (String × RawExpr) :=
  (rawAssignments expression).filter fun (field, _) => historyStateField field

def modeledStateField (field : String) : Bool :=
  businessStateField field || historyStateField field

def assignmentsUseOnlyModeledState (expression : RawExpr) : Bool :=
  (rawAssignments expression).all fun (field, _) => modeledStateField field

/-- The converter and validator share one acceptance boundary: syntax is
    supported exactly when the bounded decoder succeeds. This prevents a
    validation/decoding mismatch from silently erasing an AST subtree. -/
def rawExprJsonSupported (json : Json) : Bool := (parseRawExpr json).isSome

@[simp] theorem rawExprJsonSupported_iff_parse_succeeds (json : Json) :
    rawExprJsonSupported json = true ↔ ∃ expression, parseRawExpr json = some expression := by
  simp [rawExprJsonSupported, Option.isSome_iff_exists]

def actionRawExpressionJsonSupported (root : Json) (name : String) : Bool :=
  match uniqueActionDeclaration root name with
  | none => false
  | some declaration =>
      match actionRawExpression root name, (declaration.getObjVal? "expr").toOption with
      | some _, some expression => rawExprJsonSupported expression
      | _, _ => false

theorem assignmentsUseOnlyModeledState_sound (expression : RawExpr)
    (h : assignmentsUseOnlyModeledState expression = true) :
    ∀ field value, (field, value) ∈ rawAssignments expression → modeledStateField field = true := by
  intro field value hPair
  unfold assignmentsUseOnlyModeledState at h
  have hAll := List.all_eq_true.mp h
  have hKnown := hAll (field, value) hPair
  simpa [modeledStateField] using hKnown

def businessAssignmentsMatch (root : Json) (actionName : String)
    (expected : List (String × RawExpr)) : Bool :=
  match actionRawExpression root actionName with
  | none => false
  | some expression => decide (projectBusinessAssignments expression = expected)

theorem businessAssignmentsMatch_sound (root : Json) (actionName : String)
    (expected : List (String × RawExpr)) (expression : RawExpr)
    (hExpression : actionRawExpression root actionName = some expression)
    (hMatch : businessAssignmentsMatch root actionName expected = true) :
    projectBusinessAssignments expression = expected := by
  unfold businessAssignmentsMatch at hMatch
  rw [hExpression] at hMatch
  exact of_decide_eq_true hMatch

def actionContainsAll (root : Json) (actionName : String) (fragments : List RawExpr) : Bool :=
  match actionRawExpression root actionName with
  | none => false
  | some expression => fragments.all (rawContains expression)

theorem actionContainsAll_sound (root : Json) (actionName : String)
    (fragments : List RawExpr) (expression : RawExpr)
    (hExpression : actionRawExpression root actionName = some expression)
    (hContains : actionContainsAll root actionName fragments = true) :
    ∀ fragment ∈ fragments, rawContains expression fragment = true := by
  rw [actionContainsAll, hExpression] at hContains
  exact List.all_eq_true.mp hContains

def rawN (name : String) : RawExpr := .name name
def rawInt (value : Nat) : RawExpr := .integer value
def rawApp (opcode : String) (arguments : List RawExpr) : RawExpr :=
  .app opcode (RawExprList.ofList arguments)
def rawEffectAppend (events : List String) : RawExpr :=
  events.foldl (fun trace event => rawApp "append" [trace, .string event]) (rawN "effectTrace")
def rawAssign (name : String) (value : RawExpr) : RawExpr :=
  rawApp "assign" [.name name, value]

theorem rawAssign_eq_rawPathAssignmentExpr (assignment : String × RawExpr) :
    rawAssign assignment.1 assignment.2 = rawPathAssignmentExpr assignment := by
  rcases assignment with ⟨field, rhs⟩
  rfl
def rawNot (value : RawExpr) : RawExpr := rawApp "not" [value]
def rawAdd (left right : RawExpr) : RawExpr := rawApp "iadd" [left, right]
def rawEq (left right : RawExpr) : RawExpr := rawApp "eq" [left, right]
def rawNeq (left right : RawExpr) : RawExpr := rawApp "neq" [left, right]
def rawIn (left right : RawExpr) : RawExpr := rawApp "in" [left, right]
def rawWithinBalance : RawExpr :=
  rawApp "ilte" [rawAdd (rawN "used") (rawN "requestDays"), rawN "total"]
def rawOverBalance : RawExpr :=
  rawApp "igt" [rawAdd (rawN "used") (rawN "requestDays"), rawN "total"]
/- Build a conditional chain whose true edge continues and whose false edge
   executes the same leaf action. -/
def nestRawIteTrue (depth : Nat) (condition leafAction : RawExpr) : RawExpr :=
  match depth with
  | 0 => leafAction
  | depth + 1 => rawApp "ite" [condition,
      nestRawIteTrue depth condition leafAction, leafAction]

/-- A finite sequence of branch choices around a single leaf. At each level
    exactly the recorded side continues the chain; the other side terminates at
    the same leaf. This represents any selected path through a conditional
    spine, including mixtures of true and false edges. -/
def nestRawIteDecisions : List (RawExpr × Bool) → RawExpr → RawExpr
  | [], leafAction => leafAction
  | (condition, takeTrue) :: rest, leafAction =>
      rawApp "ite"
        [condition,
          if takeTrue then nestRawIteDecisions rest leafAction else leafAction,
          if takeTrue then leafAction else nestRawIteDecisions rest leafAction]

def rawDecisionGuard (decision : RawExpr × Bool) : RawExpr :=
  if decision.2 then decision.1 else rawApp "not" [decision.1]

def rawDecisionGuards (decisions : List (RawExpr × Bool)) : List RawExpr :=
  decisions.map rawDecisionGuard

/-- A binary tree of conditional guards whose leaves are single assignments.
    This shape is useful for a compositional correspondence theorem: unlike a
    conditional spine, either branch may itself be a distinct subtree. -/
inductive RawSingleWriteTree where
  | assign (field : String) (rhs : RawExpr)
  | branch (condition : RawExpr) (yes no : RawSingleWriteTree)
  deriving Repr, DecidableEq

def RawSingleWriteTree.toRawExpr : RawSingleWriteTree → RawExpr
  | .assign field rhs => rawAssign field rhs
  | .branch condition yes no => rawApp "ite"
      [condition, yes.toRawExpr, no.toRawExpr]

def RawSingleWriteTree.height : RawSingleWriteTree → Nat
  | .assign _ _ => 0
  | .branch _ yes no => max yes.height no.height + 1

/-- A binary conditional tree whose leaves can contain any finite literal
    `actionAll` assignment list. Assignment RHSs are evaluated in one shared
    pre-state, matching the runtime action evaluator. -/
inductive RawAssignmentListTree where
  | leaf (assignments : List (String × RawExpr))
  | branch (condition : RawExpr) (yes no : RawAssignmentListTree)
  deriving Repr, DecidableEq

def RawAssignmentListTree.toRawExpr : RawAssignmentListTree → RawExpr
  | .leaf assignments => rawApp "actionAll"
      (assignments.map fun pair => rawAssign pair.1 pair.2)
  | .branch condition yes no => rawApp "ite"
      [condition, yes.toRawExpr, no.toRawExpr]

def RawAssignmentListTree.toActionAllTail : RawAssignmentListTree → List RawExpr
  | .leaf assignments => assignments.map fun pair => rawAssign pair.1 pair.2
  | .branch condition yes no => [rawApp "ite" [condition, yes.toRawExpr, no.toRawExpr]]

def RawAssignmentListTree.height : RawAssignmentListTree → Nat
  | .leaf _ => 0
  | .branch _ yes no => max yes.height no.height + 1

/-- The finite shape of the generated Rails actions: a source-ordered prefix
    of actionAll guards followed by either one conditional assignment tree or
    one assignment-list leaf. -/
structure RawGuardedActionPlan where
  guards : List RawExpr
  tree : RawAssignmentListTree
  deriving Repr, DecidableEq

def RawGuardedActionPlan.toRawExpr (plan : RawGuardedActionPlan) : RawExpr :=
  rawApp "actionAll" (plan.guards ++ plan.tree.toActionAllTail)

def RawExprList.toList : RawExprList → List RawExpr
  | .nil => []
  | .cons head tail => head :: tail.toList

@[simp] theorem RawExprList.toList_ofList (expressions : List RawExpr) :
    (RawExprList.ofList expressions).toList = expressions := by
  induction expressions with
  | nil => rfl
  | cons head tail ih => simp [RawExprList.ofList, RawExprList.toList, ih]

/-- A literal assignment-list leaf has one empty-guard path with the source
    assignments in order. -/
theorem rawActionPathAssignmentsFuel_assignmentListLeaf_exact
    (fuel : Nat) (assignments : List (String × RawExpr)) :
    rawActionPathAssignmentsFuel (fuel + 2)
      (RawAssignmentListTree.leaf assignments).toRawExpr = [([], assignments)] := by
  simp only [RawAssignmentListTree.toRawExpr, rawApp,
    rawActionPathAssignmentsFuel]
  change rawArgsActionPathAssignmentsFuel (fuel + 2)
    (RawExprList.ofList (assignments.map fun pair => rawAssign pair.1 pair.2)) = _
  have hRaw : assignments.map (fun pair => rawAssign pair.1 pair.2) =
      assignments.map rawPathAssignmentExpr := by
    apply List.map_congr_left
    intro pair _
    rcases pair with ⟨field, rhs⟩
    rfl
  rw [hRaw]
  exact rawArgsActionPathAssignmentsFuel_literalAssignments fuel assignments

def rawAssignmentOfExpr? (expression : RawExpr) :
    Option { assignment : String × RawExpr // expression = rawPathAssignmentExpr assignment } :=
  match expression with
  | .app "assign" (.cons (.name field) (.cons rhs .nil)) =>
      some ⟨(field, rhs), by simp [rawPathAssignmentExpr]⟩
  | _ => none

def rawAssignmentListOfArgs? : (arguments : RawExprList) →
    Option { assignments : List (String × RawExpr) //
      arguments = RawExprList.ofList (assignments.map rawPathAssignmentExpr) }
  | .nil => some ⟨[], rfl⟩
  | .cons head tail =>
      match rawAssignmentOfExpr? head, rawAssignmentListOfArgs? tail with
      | some ⟨assignment, hHead⟩, some ⟨rest, hRest⟩ =>
          some ⟨assignment :: rest, by
            simp [RawExprList.ofList, hHead, hRest]⟩
      | _, _ => none

def rawAssignmentListTreeOfExprFuel : Nat → (expression : RawExpr) →
    Option { tree : RawAssignmentListTree // tree.toRawExpr = expression }
  | 0, _ => none
  | fuel + 1, .app "actionAll" arguments => do
      let assignments ← rawAssignmentListOfArgs? arguments
      have hMap : assignments.1.map (fun pair => rawAssign pair.1 pair.2) =
          assignments.1.map rawPathAssignmentExpr := by
        exact List.map_congr_left (fun pair _ => rawAssign_eq_rawPathAssignmentExpr pair)
      pure ⟨.leaf assignments.1, by
        simp only [RawAssignmentListTree.toRawExpr, rawApp]
        change RawExpr.app "actionAll" (RawExprList.ofList
          (assignments.1.map (fun pair => rawAssign pair.1 pair.2))) =
          RawExpr.app "actionAll" arguments
        congr 1
        calc
          RawExprList.ofList (assignments.1.map (fun pair => rawAssign pair.1 pair.2)) =
              RawExprList.ofList (assignments.1.map rawPathAssignmentExpr) :=
            congrArg RawExprList.ofList hMap
          _ = arguments := assignments.2.symm⟩
  | fuel + 1, .app "ite"
      (.cons condition (.cons yesExpression (.cons noExpression .nil))) => do
      let yes ← rawAssignmentListTreeOfExprFuel fuel yesExpression
      let no ← rawAssignmentListTreeOfExprFuel fuel noExpression
      pure ⟨.branch condition yes.1 no.1, by
        simp [RawAssignmentListTree.toRawExpr, rawApp, RawExprList.ofList,
          yes.2, no.2]⟩
  | fuel + 1, .app "ite" _ => none
  | _ + 1, _ => none

def rawAssignmentListTreeOfExpr (expression : RawExpr) :
    Option { tree : RawAssignmentListTree // tree.toRawExpr = expression } :=
  rawAssignmentListTreeOfExprFuel rawExprDecodeFuelBound expression

def rawActionLambdaTree? (expression : RawExpr) :
    Option (List String × RawAssignmentListTree) :=
  match expression with
  | .lambda parameters body =>
      (rawAssignmentListTreeOfExpr body).map fun tree => (parameters, tree.1)
  | _ => none

/-- Decode a generated actionAll list by retaining its guard prefix and
    parsing the remaining assignment list or conditional tree. -/
def rawGuardedActionPlanOfList? : List RawExpr → Option RawGuardedActionPlan
  | [] => none
  | head :: tail =>
      match head with
      | .app "assign" _ => do
          let assignments ← (head :: tail).mapM fun expression =>
            (rawAssignmentOfExpr? expression).map Subtype.val
          pure ⟨[], .leaf assignments⟩
      | .app "ite" _ =>
          match tail with
          | [] => do
              let tree ← rawAssignmentListTreeOfExpr head
              pure ⟨[], tree.1⟩
          | _ => none
      | _ => do
          let rest ← rawGuardedActionPlanOfList? tail
          pure ⟨head :: rest.guards, rest.tree⟩

def rawActionLambdaPlan? (expression : RawExpr) :
    Option { result : List String × RawGuardedActionPlan //
      RawExpr.lambda result.1 result.2.toRawExpr = expression } := do
  match hExpression : expression with
  | .lambda parameters (.app "actionAll" arguments) => do
      let plan ← rawGuardedActionPlanOfList? arguments.toList
      if hPlanBody : plan.toRawExpr = .app "actionAll" arguments then
        return ⟨(parameters, plan), by
          rw [hExpression]
          exact congrArg (RawExpr.lambda parameters) hPlanBody⟩
      else none
  | _ => none

/-- Executable syntax tree for the finite action grammar emitted by the
    RSpec/Rails bridge. Unlike `RawAssignmentListTree`, a sequence may mix
    guards, assignments, and nested conditionals in source order. -/
inductive RawFiniteActionTree where
  | guard (predicate : RawExpr)
  | assign (field : String) (rhs : RawExpr)
  | sequence (actions : List RawFiniteActionTree)
  | branch (condition : RawExpr) (yes no : RawFiniteActionTree)
  deriving Repr

def rawFiniteGuardSyntaxSafe : RawExpr → Bool
  | .lambda _ _ => false
  | .app opcode _ => opcode != "actionAll" && opcode != "ite" && opcode != "assign"
  | _ => true

def RawFiniteActionTree.toRawExpr : RawFiniteActionTree → RawExpr
  | .guard predicate => predicate
  | .assign field rhs => rawAssign field rhs
  | .sequence actions => rawApp "actionAll" (actions.map RawFiniteActionTree.toRawExpr)
  | .branch condition yes no => rawApp "ite"
      [condition, yes.toRawExpr, no.toRawExpr]

def RawFiniteActionTree.height : RawFiniteActionTree → Nat
  | .guard _ | .assign _ _ => 0
  | .sequence actions => actions.foldl (fun height action => max height action.height) 0 + 1
  | .branch _ yes no => max yes.height no.height + 1

/-- Structural path summary for the finite action grammar. A guard contributes
    a path condition but no writes, assignments contribute one write, and
    sequences take the Cartesian product of component paths in source order. -/
def RawFiniteActionTree.pathAssignments : RawFiniteActionTree →
    List (List RawExpr × List (String × RawExpr))
  | .guard predicate => [([predicate], [])]
  | .assign field rhs => [([], [(field, rhs)])]
  | .sequence actions => actions.foldr
      (fun action paths => combineActionPathAssignments action.pathAssignments paths)
      [([], [])]
  | .branch condition yes no =>
      (yes.pathAssignments.map fun (path, writes) => (condition :: path, writes)) ++
      (no.pathAssignments.map fun (path, writes) =>
        (rawApp "not" [condition] :: path, writes))

/-- The recursive decoder assigns special action opcodes their own tree
    constructors. This predicate records that a guard node is therefore a
    genuine leaf rather than syntax the path extractor would further inspect. -/
def RawFiniteActionTree.syntaxSafe : RawFiniteActionTree → Bool
  | .guard predicate => rawFiniteGuardSyntaxSafe predicate
  | .assign _ _ => true
  | .sequence actions => actions.all RawFiniteActionTree.syntaxSafe
  | .branch _ yes no => yes.syntaxSafe && no.syntaxSafe

private theorem rawFiniteActionTree_paths_initial_le
    (initial : Nat) (actions : List RawFiniteActionTree) :
    initial ≤ actions.foldl (fun height action => max height action.height) initial := by
  induction actions generalizing initial with
  | nil => simp
  | cons head tail ih =>
      exact Nat.le_trans (Nat.le_max_left initial head.height) (ih (max initial head.height))

private theorem rawFiniteActionTree_paths_member_le
    (initial bound : Nat) (actions : List RawFiniteActionTree)
    (hFold : actions.foldl (fun height action => max height action.height) initial ≤ bound)
    (action : RawFiniteActionTree) (hMember : action ∈ actions) :
    action.height ≤ bound := by
  induction actions generalizing initial with
  | nil => simp at hMember
  | cons head tail ih =>
      simp only [List.foldl_cons] at hFold
      rcases List.mem_cons.mp hMember with hHead | hTail
      · subst action
        exact Nat.le_trans (Nat.le_max_right initial head.height)
          (Nat.le_trans (rawFiniteActionTree_paths_initial_le (max initial head.height) tail)
            hFold)
      · exact ih (max initial head.height) hFold hTail

private theorem rawFiniteActionTree_paths_sequence_args
    (fuel : Nat) (actions : List RawFiniteActionTree)
    (hPaths : ∀ action ∈ actions,
      rawActionPathAssignmentsFuel fuel action.toRawExpr = action.pathAssignments) :
    rawArgsActionPathAssignmentsFuel (fuel + 1)
        (RawExprList.ofList (actions.map RawFiniteActionTree.toRawExpr)) =
      actions.foldr
        (fun action paths => combineActionPathAssignments action.pathAssignments paths)
        [([], [])] := by
  induction actions with
  | nil => simp [rawArgsActionPathAssignmentsFuel, RawExprList.ofList]
  | cons head tail ih =>
      have hPathsTail : ∀ action ∈ tail,
          rawActionPathAssignmentsFuel fuel action.toRawExpr = action.pathAssignments := by
        intro action hMember
        exact hPaths action (by simp [hMember])
      have hHead := hPaths head (by simp)
      have hTail := ih hPathsTail
      simp only [List.map_cons, RawExprList.ofList, rawArgsActionPathAssignmentsFuel]
        at hHead hTail ⊢
      rw [hHead, hTail]
      rfl

/-- The generic path/write extractor agrees with the independent structural
    summary for every finite action tree, once fuel covers its height. This
    covers mixed guards, assignments, actionAll sequences, and nested `ite`s. -/
theorem rawFiniteActionTree_pathAssignments_exact (tree : RawFiniteActionTree) :
    ∀ fuel, tree.height ≤ fuel → tree.syntaxSafe = true →
      rawActionPathAssignmentsFuel (fuel + 1) tree.toRawExpr = tree.pathAssignments := by
  intro fuel
  induction fuel generalizing tree with
  | zero =>
      intro hHeight hSafe
      cases tree with
      | guard predicate =>
          cases predicate <;>
            simp_all [RawFiniteActionTree.toRawExpr, RawFiniteActionTree.pathAssignments,
              RawFiniteActionTree.syntaxSafe, rawFiniteGuardSyntaxSafe,
              rawActionPathAssignmentsFuel]
      | assign field rhs =>
          simp [RawFiniteActionTree.toRawExpr, RawFiniteActionTree.pathAssignments,
            rawActionPathAssignmentsFuel, rawAssign,
            rawApp, RawExprList.ofList]
      | sequence actions => simp [RawFiniteActionTree.height] at hHeight
      | branch condition yes no => simp [RawFiniteActionTree.height] at hHeight
  | succ fuel ih =>
      intro hHeight hSafe
      cases tree with
      | guard predicate =>
          cases predicate <;>
            simp_all [RawFiniteActionTree.toRawExpr, RawFiniteActionTree.pathAssignments,
              RawFiniteActionTree.syntaxSafe, rawFiniteGuardSyntaxSafe,
              rawActionPathAssignmentsFuel]
      | assign field rhs =>
          simp [RawFiniteActionTree.toRawExpr, RawFiniteActionTree.pathAssignments,
            rawActionPathAssignmentsFuel, rawAssign,
            rawApp, RawExprList.ofList]
      | sequence actions =>
          simp only [RawFiniteActionTree.syntaxSafe] at hSafe
          have hMax : actions.foldl (fun height action => max height action.height) 0 ≤ fuel := by
            simp [RawFiniteActionTree.height] at hHeight
            omega
          have hPaths : ∀ action ∈ actions,
              rawActionPathAssignmentsFuel (fuel + 1) action.toRawExpr = action.pathAssignments := by
            intro action hMember
            have hAction : action.height ≤ fuel :=
              rawFiniteActionTree_paths_member_le 0 fuel actions hMax action hMember
            have hActionSafe : action.syntaxSafe = true :=
              List.all_eq_true.mp hSafe action hMember
            exact ih action hAction hActionSafe
          have hArguments := rawFiniteActionTree_paths_sequence_args (fuel + 1) actions hPaths
          simpa [RawFiniteActionTree.toRawExpr, RawFiniteActionTree.pathAssignments,
            rawActionPathAssignmentsFuel, rawApp, RawExprList.ofList] using hArguments
      | branch condition yes no =>
          have hChildren : max yes.height no.height ≤ fuel := by
            simp [RawFiniteActionTree.height] at hHeight
            omega
          have hSafeParts : yes.syntaxSafe = true ∧ no.syntaxSafe = true := by
            simpa [RawFiniteActionTree.syntaxSafe, Bool.and_eq_true] using hSafe
          have hYes := ih yes (by omega) hSafeParts.1
          have hNo := ih no (by omega) hSafeParts.2
          simp only [RawFiniteActionTree.toRawExpr, RawFiniteActionTree.pathAssignments,
            rawApp, rawActionPathAssignmentsFuel, RawExprList.ofList] at hYes hNo ⊢
          rw [hYes, hNo]

def rawFiniteActionTreeOfExprFuel : Nat → RawExpr → Option RawFiniteActionTree
  | 0, _ => none
  | fuel + 1, .lambda _ body => rawFiniteActionTreeOfExprFuel fuel body
  | fuel + 1, .app "actionAll" arguments => do
      let actions ← arguments.toList.mapM (rawFiniteActionTreeOfExprFuel fuel)
      pure (.sequence actions)
  | fuel + 1, .app "ite" arguments => do
      match arguments.toList with
      | [condition, yesExpression, noExpression] =>
          let yes ← rawFiniteActionTreeOfExprFuel fuel yesExpression
          let no ← rawFiniteActionTreeOfExprFuel fuel noExpression
          pure (.branch condition yes no)
      | _ => none
  | _ + 1, .app "assign" arguments =>
      match arguments.toList with
      | [.name field, rhs] => some (.assign field rhs)
      | _ => none
  | _ + 1, expression => some (.guard expression)
termination_by fuel _expression => fuel
decreasing_by all_goals omega

def rawFiniteActionTreeOfExpr (expression : RawExpr) :
    Option { tree : RawFiniteActionTree // tree.toRawExpr = expression } := do
  let tree ← rawFiniteActionTreeOfExprFuel rawExprDecodeFuelBound expression
  if h : tree.toRawExpr = expression then
    return ⟨tree, h⟩
  else none

def rawFiniteActionLambdaTree? (expression : RawExpr) :
    Option { result : List String × RawFiniteActionTree //
      RawExpr.lambda result.1 result.2.toRawExpr = expression } := do
  match hExpression : expression with
  | .lambda parameters body => do
      let tree ← rawFiniteActionTreeOfExpr body
      return ⟨(parameters, tree.1), by
        rw [hExpression]
        exact congrArg (RawExpr.lambda parameters) tree.2⟩
  | _ => none

private theorem list_mapM_some_output_mem {α β : Type} (f : α → Option β)
    (inputs : List α) (outputs : List β)
    (hMap : inputs.mapM f = some outputs) :
    ∀ output, output ∈ outputs → ∃ input, input ∈ inputs ∧ f input = some output := by
  induction inputs generalizing outputs with
  | nil => simp only [List.mapM_nil] at hMap; cases hMap; simp
  | cons head tail ih =>
      simp only [List.mapM_cons] at hMap
      cases hHead : f head with
      | none => simp [hHead] at hMap
      | some headOutput =>
          cases hTail : tail.mapM f with
          | none => simp [hHead, hTail] at hMap
          | some tailOutputs =>
              have hOutputs : headOutput :: tailOutputs = outputs := by
                simpa [hHead, hTail] using hMap
              cases hOutputs
              intro output hMember
              rcases List.mem_cons.mp hMember with hHeadMember | hTailMember
              · subst output
                exact ⟨head, by simp, hHead⟩
              · obtain ⟨input, hInput, hDecode⟩ := ih tailOutputs hTail output hTailMember
                exact ⟨input, by simp [hInput], hDecode⟩

private theorem rawFiniteActionTreeOfExprFuel_list_syntaxSafe
    (fuel : Nat) (expressions : List RawExpr) (trees : List RawFiniteActionTree)
    (hMap : expressions.mapM (rawFiniteActionTreeOfExprFuel fuel) = some trees)
    (hEach : ∀ expression, expression ∈ expressions → ∀ tree,
      rawFiniteActionTreeOfExprFuel fuel expression = some tree → tree.syntaxSafe = true) :
    trees.all RawFiniteActionTree.syntaxSafe = true := by
  apply List.all_eq_true.mpr
  intro tree hTree
  obtain ⟨expression, hExpression, hDecode⟩ :=
    list_mapM_some_output_mem (rawFiniteActionTreeOfExprFuel fuel)
      expressions trees hMap tree hTree
  exact hEach expression hExpression tree hDecode

/-- The accepted output of the finite action decoder never treats a special
    control opcode as an ordinary guard. -/
theorem rawFiniteActionTreeOfExprFuel_syntaxSafe :
    ∀ fuel expression tree,
      rawFiniteActionTreeOfExprFuel fuel expression = some tree →
      tree.syntaxSafe = true := by
  intro fuel
  induction fuel with
  | zero => intro expression tree h; simp [rawFiniteActionTreeOfExprFuel] at h
  | succ fuel ih =>
      intro expression tree h
      cases expression with
      | name name =>
          have hTree : tree = .guard (.name name) := by
            simpa [rawFiniteActionTreeOfExprFuel] using h.symm
          subst tree
          simp [RawFiniteActionTree.syntaxSafe, rawFiniteGuardSyntaxSafe]
      | constant name =>
          have hTree : tree = .guard (.constant name) := by
            simpa [rawFiniteActionTreeOfExprFuel] using h.symm
          subst tree
          simp [RawFiniteActionTree.syntaxSafe, rawFiniteGuardSyntaxSafe]
      | string value =>
          have hTree : tree = .guard (.string value) := by
            simpa [rawFiniteActionTreeOfExprFuel] using h.symm
          subst tree
          simp [RawFiniteActionTree.syntaxSafe, rawFiniteGuardSyntaxSafe]
      | integer value =>
          have hTree : tree = .guard (.integer value) := by
            simpa [rawFiniteActionTreeOfExprFuel] using h.symm
          subst tree
          simp [RawFiniteActionTree.syntaxSafe, rawFiniteGuardSyntaxSafe]
      | boolean value =>
          have hTree : tree = .guard (.boolean value) := by
            simpa [rawFiniteActionTreeOfExprFuel] using h.symm
          subst tree
          simp [RawFiniteActionTree.syntaxSafe, rawFiniteGuardSyntaxSafe]
      | lambda parameters body =>
          exact ih body tree (by simpa [rawFiniteActionTreeOfExprFuel] using h)
      | app opcode arguments =>
          by_cases hAll : opcode = "actionAll"
          · subst opcode
            simp only [rawFiniteActionTreeOfExprFuel, bind, Option.bind, pure,
              Pure.pure] at h
            cases hMap : List.mapM (rawFiniteActionTreeOfExprFuel fuel)
                arguments.toList with
            | none => simp [hMap] at h
            | some trees =>
                have hTree : RawFiniteActionTree.sequence trees = tree := by
                  simpa [hMap] using h
                cases hTree
                have hSafeChildren := rawFiniteActionTreeOfExprFuel_list_syntaxSafe
                  fuel arguments.toList trees hMap (by
                    intro child _ childTree hChildDecode
                    exact ih child childTree hChildDecode)
                simpa [RawFiniteActionTree.syntaxSafe] using hSafeChildren
          · by_cases hIte : opcode = "ite"
            · subst opcode
              cases hArgs : arguments.toList with
              | nil => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
              | cons condition tail =>
                  cases tail with
                  | nil => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
                  | cons yesExpr tail =>
                      cases tail with
                      | nil => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
                      | cons noExpr tail =>
                          cases tail with
                          | nil =>
                              simp only [rawFiniteActionTreeOfExprFuel, hArgs,
                                bind, Option.bind, pure, Pure.pure] at h
                              cases hYes : rawFiniteActionTreeOfExprFuel fuel yesExpr with
                              | none => simp [hYes] at h
                              | some yes =>
                                  cases hNo : rawFiniteActionTreeOfExprFuel fuel noExpr with
                                  | none => simp [hYes, hNo] at h
                                  | some no =>
                                      have hTree : RawFiniteActionTree.branch condition yes no = tree := by
                                        simpa [hYes, hNo] using h
                                      cases hTree
                                      have hYesSafe := ih yesExpr yes hYes
                                      have hNoSafe := ih noExpr no hNo
                                      simp [RawFiniteActionTree.syntaxSafe, hYesSafe, hNoSafe]
                          | cons _ _ => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
            · by_cases hAssign : opcode = "assign"
              · subst opcode
                cases hArgs : arguments.toList with
                | nil => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
                | cons first tail =>
                    cases tail with
                    | nil => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
                    | cons rhs rest =>
                        cases rest with
                        | nil =>
                            cases first with
                            | name field =>
                                simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
                                cases h
                                simp [RawFiniteActionTree.syntaxSafe]
                            | constant _ => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
                            | string _ => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
                            | integer _ => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
                            | boolean _ => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
                            | lambda _ _ => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
                            | app _ _ => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
                        | cons _ _ => simp [rawFiniteActionTreeOfExprFuel, hArgs] at h
              · simp [rawFiniteActionTreeOfExprFuel, hAll, hIte, hAssign] at h
                cases h
                simp [RawFiniteActionTree.syntaxSafe, rawFiniteGuardSyntaxSafe,
                  hAll, hIte, hAssign]

theorem rawFiniteActionTreeOfExpr_success_syntaxSafe (expression : RawExpr)
    (decoded : { tree : RawFiniteActionTree // tree.toRawExpr = expression })
    (hDecode : rawFiniteActionTreeOfExpr expression = some decoded) :
    decoded.val.syntaxSafe = true := by
  cases hFuel : rawFiniteActionTreeOfExprFuel rawExprDecodeFuelBound expression with
  | none => simp [rawFiniteActionTreeOfExpr, hFuel] at hDecode
  | some tree =>
      have hTree : tree = decoded.val := by
        have hValue := congrArg (Option.map Subtype.val) hDecode
        have hParts : tree.toRawExpr = expression ∧ tree = decoded.val := by
          simpa [rawFiniteActionTreeOfExpr, hFuel] using hValue
        exact hParts.2
      rw [← hTree]
      exact rawFiniteActionTreeOfExprFuel_syntaxSafe
        rawExprDecodeFuelBound expression tree hFuel


def rawFiniteActionLambdaTreeValue? (expression : RawExpr) :
    Option (List String × RawFiniteActionTree) :=
  match expression with
  | .lambda parameters body =>
      (rawFiniteActionTreeOfExpr body).map fun tree => (parameters, tree.val)
  | _ => none

def rawFiniteActionLambdaTreeProjection? (expression : RawExpr) :
    Option (List String × RawFiniteActionTree) :=
  (rawFiniteActionLambdaTree? expression).map Subtype.val

theorem rawFiniteActionLambdaTreeValue_eq_projection (expression : RawExpr) :
    rawFiniteActionLambdaTreeValue? expression =
      rawFiniteActionLambdaTreeProjection? expression := by
  cases expression with
  | lambda parameters body =>
      cases hTree : rawFiniteActionTreeOfExprFuel rawExprDecodeFuelBound body with
      | none => simp [rawFiniteActionLambdaTreeValue?, rawFiniteActionLambdaTreeProjection?,
          rawFiniteActionLambdaTree?, rawFiniteActionTreeOfExpr, hTree]
      | some tree =>
          by_cases hRoundTrip : tree.toRawExpr = body <;>
            simp [rawFiniteActionLambdaTreeValue?, rawFiniteActionLambdaTreeProjection?,
              rawFiniteActionLambdaTree?, rawFiniteActionTreeOfExpr, hTree, hRoundTrip]
  | name _ => simp [rawFiniteActionLambdaTreeValue?, rawFiniteActionLambdaTreeProjection?,
      rawFiniteActionLambdaTree?]
  | constant _ => simp [rawFiniteActionLambdaTreeValue?, rawFiniteActionLambdaTreeProjection?,
      rawFiniteActionLambdaTree?]
  | string _ => simp [rawFiniteActionLambdaTreeValue?, rawFiniteActionLambdaTreeProjection?,
      rawFiniteActionLambdaTree?]
  | integer _ => simp [rawFiniteActionLambdaTreeValue?, rawFiniteActionLambdaTreeProjection?,
      rawFiniteActionLambdaTree?]
  | boolean _ => simp [rawFiniteActionLambdaTreeValue?, rawFiniteActionLambdaTreeProjection?,
      rawFiniteActionLambdaTree?]
  | app _ _ => simp [rawFiniteActionLambdaTreeValue?, rawFiniteActionLambdaTreeProjection?,
      rawFiniteActionLambdaTree?]

theorem rawFiniteActionLambdaTreeValue_success_syntaxSafe (expression : RawExpr)
    (decoded : List String × RawFiniteActionTree)
    (hDecode : rawFiniteActionLambdaTreeValue? expression = some decoded) :
    decoded.2.syntaxSafe = true := by
  cases expression with
  | lambda parameters body =>
      cases hTree : rawFiniteActionTreeOfExpr body with
      | none => simp [rawFiniteActionLambdaTreeValue?, hTree] at hDecode
      | some tree =>
          have hPair : (parameters, tree.val) = decoded := by
            simpa [rawFiniteActionLambdaTreeValue?, hTree] using hDecode
          rw [← congrArg Prod.snd hPair]
          exact rawFiniteActionTreeOfExpr_success_syntaxSafe body tree hTree
  | name _ => simp [rawFiniteActionLambdaTreeValue?] at hDecode
  | constant _ => simp [rawFiniteActionLambdaTreeValue?] at hDecode
  | string _ => simp [rawFiniteActionLambdaTreeValue?] at hDecode
  | integer _ => simp [rawFiniteActionLambdaTreeValue?] at hDecode
  | boolean _ => simp [rawFiniteActionLambdaTreeValue?] at hDecode
  | app _ _ => simp [rawFiniteActionLambdaTreeValue?] at hDecode


def expectedActionGuards : List (String × List RawExpr) := [
  ("approve", [rawNeq (rawN "actor") (rawN "owner"),
    rawEq (rawN "actor") (rawN "manager"), rawIn (rawN "request") (rawN "requestRows"),
    rawIn (rawN "request") (rawN "approved"),
    rawNot (rawIn (rawN "request") (rawN "approved")), rawWithinBalance]),
  ("reject", [rawNeq (rawN "actor") (rawN "owner"),
    rawEq (rawN "actor") (rawN "manager"), rawIn (rawN "request") (rawN "requestRows"),
    rawNot (rawIn (rawN "request") (rawN "approved")), rawOverBalance]),
  ("retryApprove", [rawNeq (rawN "actor") (rawN "owner"),
    rawEq (rawN "actor") (rawN "manager"), rawIn (rawN "request") (rawN "requestRows"),
    rawIn (rawN "request") (rawN "approved")]),
  ("denyApproval", [rawEq (rawN "actor") (rawN "peer"),
    rawIn (rawN "request") (rawN "requestRows")]),
  ("createRequest", [rawEq (rawN "actor") (rawN "owner"),
    rawIn (rawN "request") (rawN "requestRows"), rawEq (rawN "request") (rawN "first"),
    rawEq (rawIn (rawN "request") (rawN "approved")) (.boolean false), rawWithinBalance]),
  ("rejectCreate", [rawEq (rawN "actor") (rawN "owner"),
    rawNot (rawIn (rawN "request") (rawN "requestRows")), rawOverBalance]),
  ("seedRequest", [rawEq (rawN "actor") (rawN "owner"),
    rawNot (rawIn (rawN "request") (rawN "requestRows")),
    rawEq (rawIn (rawN "request") (rawN "approved")) (.boolean false)])
]

def expectedActionGuardPaths : List (String × List (List RawExpr)) := [
  ("approve", [
    [rawNeq (rawN "actor") (rawN "owner"), rawEq (rawN "actor") (rawN "manager"),
      rawIn (rawN "request") (rawN "requestRows"), rawIn (rawN "request") (rawN "approved")],
    [rawNeq (rawN "actor") (rawN "owner"), rawEq (rawN "actor") (rawN "manager"),
      rawIn (rawN "request") (rawN "requestRows"),
      rawNot (rawIn (rawN "request") (rawN "approved")),
      rawNot (rawIn (rawN "request") (rawN "approved")), rawWithinBalance]]),
  ("reject", [[rawNeq (rawN "actor") (rawN "owner"),
    rawEq (rawN "actor") (rawN "manager"), rawIn (rawN "request") (rawN "requestRows"),
    rawNot (rawIn (rawN "request") (rawN "approved")), rawOverBalance]]),
  ("retryApprove", [[rawNeq (rawN "actor") (rawN "owner"),
    rawEq (rawN "actor") (rawN "manager"), rawIn (rawN "request") (rawN "requestRows"),
    rawIn (rawN "request") (rawN "approved")]]),
  ("denyApproval", [[rawEq (rawN "actor") (rawN "peer"),
    rawIn (rawN "request") (rawN "requestRows")]]),
  ("createRequest", [
    [rawEq (rawN "actor") (rawN "owner"), rawIn (rawN "request") (rawN "requestRows"),
      rawEq (rawN "request") (rawN "first"), rawEq (rawN "requestKeyFirst") (rawN "key")],
    [rawEq (rawN "actor") (rawN "owner"), rawIn (rawN "request") (rawN "requestRows"),
      rawNot (rawEq (rawN "request") (rawN "first")),
      rawEq (rawN "requestKeySecond") (rawN "key")],
    [rawEq (rawN "actor") (rawN "owner"),
      rawNot (rawIn (rawN "request") (rawN "requestRows")),
      rawEq (rawIn (rawN "request") (rawN "approved")) (.boolean false), rawWithinBalance]]),
  ("rejectCreate", [[rawEq (rawN "actor") (rawN "owner"),
    rawNot (rawIn (rawN "request") (rawN "requestRows")), rawOverBalance]]),
  ("seedRequest", [[rawEq (rawN "actor") (rawN "owner"),
    rawNot (rawIn (rawN "request") (rawN "requestRows")),
    rawEq (rawIn (rawN "request") (rawN "approved")) (.boolean false)]])
]

def commonActionPathWriteFields : List String := [
  "used", "lastStatus", "approved", "approverFirst", "approverSecond",
  "trace", "actorTrace", "dayTrace", "statusHistory", "usedHistory",
  "actorHistory", "requestHistory", "requestRows", "requestKeyFirst",
  "requestKeySecond", "transactionDepth", "effectTrace", "operationHistory",
  "operationRequestHistory", "operationActorHistory", "operationDayHistory"
]

def createFreshPathWriteFields : List String := [
  "used", "lastStatus", "approved", "approverFirst", "approverSecond",
  "trace", "actorTrace", "dayTrace", "statusHistory", "usedHistory",
  "actorHistory", "requestHistory", "transactionDepth", "requestRows",
  "requestKeyFirst", "requestKeySecond", "effectTrace", "operationHistory",
  "operationRequestHistory", "operationActorHistory", "operationDayHistory"
]

def expectedActionPathWriteFields : List (String × List (List String)) := [
  ("approve", [commonActionPathWriteFields, commonActionPathWriteFields]),
  ("reject", [commonActionPathWriteFields]), ("retryApprove", [commonActionPathWriteFields]),
  ("denyApproval", [commonActionPathWriteFields]),
  ("createRequest", [commonActionPathWriteFields, commonActionPathWriteFields,
    createFreshPathWriteFields]),
  ("rejectCreate", [commonActionPathWriteFields]),
  ("seedRequest", [commonActionPathWriteFields])
]

def actionPathWriteFieldsMatch (root : Json) (actionName : String)
    (expected : List (List String)) : Bool :=
  match actionRawExpression root actionName with
  | none => false
  | some expression => decide
      (((rawActionPathAssignments expression).map fun (_, writes) => writes.map Prod.fst) = expected)

def leafActionPathWriteFieldsRecognized (root : Json) : Bool :=
  expectedActionPathWriteFields.all fun (actionName, expected) =>
    actionPathWriteFieldsMatch root actionName expected

def actionGuardPathsMatch (root : Json) (actionName : String)
    (expected : List (List RawExpr)) : Bool :=
  match actionRawExpression root actionName with
  | none => false
  | some expression => decide (rawActionGuardPaths expression = expected)

def leafActionGuardPathsRecognized (root : Json) : Bool :=
  expectedActionGuardPaths.all fun (actionName, expected) =>
    actionGuardPathsMatch root actionName expected

structure GuardEnvironment where
  actorId : Nat
  requestId : Nat
  hasRequestRow : Bool
  alreadyApproved : Bool
  used : Nat
  requestDays : Nat
  total : Nat
  deriving Repr, DecidableEq

inductive GuardScalar where
  | natural (value : Nat)
  | boolean (value : Bool)
  deriving Repr, DecidableEq

instance : BEq GuardScalar where
  beq left right := match left, right with
    | .natural a, .natural b => a == b
    | .boolean a, .boolean b => a == b
    | _, _ => false

@[simp] theorem guardScalar_natural_ne (left right : Nat) :
    (GuardScalar.natural left != GuardScalar.natural right) = (left != right) := rfl

@[simp] theorem guardScalar_natural_beq (left right : Nat) :
    (GuardScalar.natural left == GuardScalar.natural right) = (left == right) := rfl

@[simp] theorem guardScalar_boolean_beq (left right : Bool) :
    (GuardScalar.boolean left == GuardScalar.boolean right) = (left == right) := rfl

def evalGuardScalar (environment : GuardEnvironment) : RawExpr → Option GuardScalar
  | .name "actor" => some (.natural environment.actorId)
  | .name "owner" => some (.natural 1)
  | .name "manager" => some (.natural 10)
  | .name "peer" => some (.natural 11)
  | .name "request" => some (.natural environment.requestId)
  | .name "first" => some (.natural 1)
  | .name "used" => some (.natural environment.used)
  | .name "requestDays" => some (.natural environment.requestDays)
  | .name "total" => some (.natural environment.total)
  | .integer value => some (.natural value)
  | .boolean value => some (.boolean value)
  | _ => none

def evalRawGuard (environment : GuardEnvironment) : RawExpr → Option Bool
  | .app "eq" (.cons (.app "in" (.cons (.name "request")
      (.cons (.name "approved") .nil))) (.cons (.boolean false) .nil)) =>
      some (!environment.alreadyApproved)
  | .app "eq" (.cons left (.cons right .nil)) => do
      let leftValue ← evalGuardScalar environment left
      let rightValue ← evalGuardScalar environment right
      pure (leftValue == rightValue)
  | .app "neq" (.cons left (.cons right .nil)) => do
      let leftValue ← evalGuardScalar environment left
      let rightValue ← evalGuardScalar environment right
      pure (leftValue != rightValue)
  | .app "in" (.cons (.name "request") (.cons (.name "requestRows") .nil)) =>
      some environment.hasRequestRow
  | .app "in" (.cons (.name "request") (.cons (.name "approved") .nil)) =>
      some environment.alreadyApproved
  | .app "not" (.cons predicate .nil) => do
      let value ← evalRawGuard environment predicate
      pure (!value)
  | .app "ilte" (.cons (.app "iadd" (.cons (.name "used")
      (.cons (.name "requestDays") .nil))) (.cons (.name "total") .nil)) =>
      some (environment.used + environment.requestDays ≤ environment.total)
  | .app "igt" (.cons (.app "iadd" (.cons (.name "used")
      (.cons (.name "requestDays") .nil))) (.cons (.name "total") .nil)) =>
      some (environment.used + environment.requestDays > environment.total)
  | _ => none

def expectedActionGuardsEvaluable (environment : GuardEnvironment) : Bool :=
  expectedActionGuards.all fun (_, guards) =>
    guards.all fun guard => (evalRawGuard environment guard).isSome

theorem expectedActionGuardsEvaluable_sound (environment : GuardEnvironment) :
    expectedActionGuardsEvaluable environment = true := by
  simp [expectedActionGuardsEvaluable, expectedActionGuards, evalRawGuard,
    evalGuardScalar, rawN, rawApp, rawEq, rawNeq, rawIn,
    rawNot, rawAdd, rawWithinBalance, rawOverBalance, RawExprList.ofList]
/-! Runtime domain for the finite Quint evaluator. -/
inductive RuntimeValue where
  | bool (value : Bool)
  | nat (value : Nat)
  | text (value : String)
  | sequence (values : List RuntimeValue)
  | set (values : List RuntimeValue)
  deriving Repr

abbrev RuntimeEnvironment := List (String × RuntimeValue)
abbrev RuntimeUpdates := List (String × RuntimeValue)

def runtimeScalarValue : RuntimeValue → Bool
  | .bool _ | .nat _ | .text _ => true
  | .sequence _ | .set _ => false

def runtimeScalarValues (values : List RuntimeValue) : Bool :=
  values.all runtimeScalarValue

def runtimeScalarEq (left right : RuntimeValue) : Bool :=
  match left, right with
  | .bool a, .bool b => a == b
  | .nat a, .nat b => a == b
  | .text a, .text b => a == b
  | _, _ => false

def runtimeScalarMember (value : RuntimeValue) (values : List RuntimeValue) : Bool :=
  values.any (runtimeScalarEq value)

def runtimeScalarListEq : List RuntimeValue → List RuntimeValue → Bool
  | [], [] => true
  | left :: lefts, right :: rights =>
      runtimeScalarEq left right && runtimeScalarListEq lefts rights
  | _, _ => false

def runtimeScalarSubset : List RuntimeValue → List RuntimeValue → Bool
  | [], _ => true
  | value :: rest, other =>
      runtimeScalarMember value other && runtimeScalarSubset rest other

def runtimeScalarSetEq (left right : List RuntimeValue) : Bool :=
  runtimeScalarSubset left right && runtimeScalarSubset right left

def runtimeEqualitySupported : RuntimeValue → Bool
  | .bool _ | .nat _ | .text _ => true
  | .sequence values | .set values => runtimeScalarValues values

def runtimeValueEq (left right : RuntimeValue) : Bool :=
  match left, right with
  | .bool a, .bool b => a == b
  | .nat a, .nat b => a == b
  | .text a, .text b => a == b
  | .sequence a, .sequence b => runtimeScalarListEq a b
  | .set a, .set b => runtimeScalarSetEq a b
  | _, _ => false

def runtimeMember (value : RuntimeValue) (values : List RuntimeValue) : Bool :=
  values.any (runtimeScalarEq value)

def runtimeUnion (left right : List RuntimeValue) : List RuntimeValue :=
  right.foldl (fun result value =>
    if runtimeMember value result then result else result ++ [value]) left

theorem runtimeScalarSubset_sound (left right : List RuntimeValue)
    (h : runtimeScalarSubset left right = true) :
    ∀ value, value ∈ left → runtimeScalarMember value right = true := by
  induction left with
  | nil => simp
  | cons head tail ih =>
      simp only [runtimeScalarSubset, Bool.and_eq_true] at h
      intro value hMember
      simp only [List.mem_cons] at hMember
      rcases hMember with hHead | hTail
      · subst value
        exact h.1
      · exact ih h.2 value hTail

theorem runtimeScalarSubset_of_member (left right : List RuntimeValue)
    (h : ∀ value, value ∈ left → runtimeScalarMember value right = true) :
    runtimeScalarSubset left right = true := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
      simp only [runtimeScalarSubset, Bool.and_eq_true]
      exact ⟨h head (by simp), ih (by
        intro value hValue
        exact h value (by simp [hValue]))⟩

theorem runtimeScalarValues_append (values : List RuntimeValue) (value : RuntimeValue)
    (hValues : runtimeScalarValues values = true)
    (hValue : runtimeScalarValue value = true) :
    runtimeScalarValues (values ++ [value]) = true := by
  apply List.all_eq_true.mpr
  intro candidate hCandidate
  simp only [List.mem_append, List.mem_singleton] at hCandidate
  rcases hCandidate with hCandidate | hCandidate
  · exact List.all_eq_true.mp hValues candidate hCandidate
  · subst candidate
    exact hValue

theorem runtimeUnion_preserves_scalar_values (left right : List RuntimeValue)
    (hLeft : runtimeScalarValues left = true)
    (hRight : runtimeScalarValues right = true) :
    runtimeScalarValues (runtimeUnion left right) = true := by
  unfold runtimeUnion
  induction right generalizing left with
  | nil => simpa [runtimeScalarValues] using hLeft
  | cons head tail ih =>
      have hHead : runtimeScalarValue head = true :=
        (List.all_eq_true.mp hRight) head (by simp)
      have hTail : runtimeScalarValues tail = true := by
        apply List.all_eq_true.mpr
        intro value hValue
        exact List.all_eq_true.mp hRight value (by simp [hValue])
      have hNext : runtimeScalarValues
          (if runtimeMember head left then left else left ++ [head]) = true := by
        split
        · exact hLeft
        · exact runtimeScalarValues_append left head hLeft hHead
      simpa only [List.foldl_cons] using ih
        (if runtimeMember head left then left else left ++ [head]) hNext hTail

def runtimeSetCardinality (values : List RuntimeValue) : Nat :=
  (values.foldl (fun seen value => if runtimeMember value seen then seen else seen ++ [value]) []).length

def runtimeLookup : RuntimeEnvironment → String → Option RuntimeValue
  | [], _ => none
  | (name, value) :: rest, field => if name == field then some value else runtimeLookup rest field

def runtimeSet : RuntimeEnvironment → String → RuntimeValue → RuntimeEnvironment
  | [], field, value => [(field, value)]
  | (name, old) :: rest, field, value =>
      if name == field then (name, value) :: rest else (name, old) :: runtimeSet rest field value

theorem runtimeLookup_runtimeSet_of_present (environment : RuntimeEnvironment)
    (field : String) (old new : RuntimeValue)
    (hPresent : runtimeLookup environment field = some old) :
    runtimeLookup (runtimeSet environment field new) field = some new := by
  induction environment with
  | nil => simp [runtimeLookup] at hPresent
  | cons entry rest ih =>
      rcases entry with ⟨name, current⟩
      by_cases hName : name == field
      · simp [runtimeLookup, runtimeSet, hName] at hPresent ⊢
      · have hTail : runtimeLookup rest field = some old := by
          simpa [runtimeLookup, hName] using hPresent
        simpa [runtimeLookup, runtimeSet, hName] using ih hTail


def evalRawOperation (opcode : String) (arguments : List RuntimeValue) :
    Option RuntimeValue :=
  match opcode, arguments with
  | "eq", [left, right] =>
      if runtimeEqualitySupported left && runtimeEqualitySupported right then
        some (.bool (runtimeValueEq left right)) else none
  | "neq", [left, right] =>
      if runtimeEqualitySupported left && runtimeEqualitySupported right then
        some (.bool (!(runtimeValueEq left right))) else none
  | "not", [.bool value] => some (.bool (!value))
  | "iadd", [.nat left, .nat right] => some (.nat (left + right))
  | "ilte", [.nat left, .nat right] => some (.bool (decide (left ≤ right)))
  | "igt", [.nat left, .nat right] => some (.bool (decide (left > right)))
  | "in", [value, .set values] =>
      if runtimeScalarValue value && runtimeScalarValues values then
        some (.bool (runtimeMember value values)) else none
  | "in", [value, .sequence values] =>
      if runtimeScalarValue value && runtimeScalarValues values then
        some (.bool (runtimeMember value values)) else none
  | "Set", [value] =>
      if runtimeScalarValue value then some (.set [value]) else none
  | "length", [.sequence values] =>
      if runtimeScalarValues values then some (.nat values.length) else none
  | "size", [.set values] =>
      if runtimeScalarValues values then some (.nat (runtimeSetCardinality values)) else none
  | "union", [.set left, .set right] =>
      if runtimeScalarValues left && runtimeScalarValues right then
        some (.set (runtimeUnion left right)) else none
  | "append", [.sequence values, value] =>
      if runtimeScalarValues values && runtimeScalarValue value then
        some (.sequence (values ++ [value])) else none
  | "ite", [.bool condition, yes, no] =>
      if runtimeEqualitySupported yes && runtimeEqualitySupported no then
        some (if condition then yes else no) else none
  | _, _ => none

theorem runtime_eq_operation_uses_set_equality :
    evalRawOperation "eq" [.set [.nat 1, .nat 2], .set [.nat 2, .nat 1]] =
      some (.bool true) := by
  simp [evalRawOperation, runtimeEqualitySupported, runtimeScalarValues,
    runtimeScalarValue, runtimeValueEq, runtimeScalarSetEq,
    runtimeScalarSubset, runtimeScalarMember, runtimeScalarEq]

theorem runtime_collection_operations_reject_nested_values :
    evalRawOperation "Set" [.sequence [.nat 1]] = none ∧
    evalRawOperation "append" [.sequence [], .set []] = none ∧
    evalRawOperation "eq" [.set [.sequence []], .set [.sequence []]] = none ∧
    evalRawOperation "ite" [.bool true, .sequence [.set []], .set []] = none := by
  simp [evalRawOperation, runtimeEqualitySupported, runtimeScalarValues,
    runtimeScalarValue]

theorem evalRawOperation_length_of_scalar_sequence (values : List RuntimeValue)
    (hValues : runtimeScalarValues values = true) :
    evalRawOperation "length" [.sequence values] = some (.nat values.length) := by
  simp [evalRawOperation, hValues]

theorem evalRawOperation_size_of_scalar_set (values : List RuntimeValue)
    (hValues : runtimeScalarValues values = true) :
    evalRawOperation "size" [.set values] = some (.nat (runtimeSetCardinality values)) := by
  simp [evalRawOperation, hValues]

theorem evalRawOperation_append_increments_length (values : List RuntimeValue)
    (value : RuntimeValue) (hValues : runtimeScalarValues values = true)
    (hValue : runtimeScalarValue value = true) :
    evalRawOperation "length" [.sequence (values ++ [value])] =
      some (.nat (values.length + 1)) := by
  rw [evalRawOperation_length_of_scalar_sequence]
  · simp
  · exact runtimeScalarValues_append values value hValues hValue

theorem evalRawOperation_size_union_singleton
    (values : List RuntimeValue) (value : RuntimeValue)
    (hValues : runtimeScalarValues values = true)
    (hValue : runtimeScalarValue value = true) :
    evalRawOperation "size" [.set (runtimeUnion values [value])] =
      some (.nat (runtimeSetCardinality (runtimeUnion values [value]))) := by
  have hSingleton : runtimeScalarValues [value] = true := by
    simpa [runtimeScalarValues] using hValue
  have hUnionValues : runtimeScalarValues (runtimeUnion values [value]) = true :=
    runtimeUnion_preserves_scalar_values values [value] hValues hSingleton
  rw [evalRawOperation_size_of_scalar_set (runtimeUnion values [value]) hUnionValues]

/-- Equality in the finite evaluator can only return its Boolean result type. -/
theorem evalRawOperation_eq_returns_bool (arguments : List RuntimeValue)
    (value : RuntimeValue)
    (h : evalRawOperation "eq" arguments = some value) :
    ∃ result : Bool, value = .bool result := by
  cases arguments with
  | nil => simp [evalRawOperation] at h
  | cons first rest =>
      cases rest with
      | nil => simp [evalRawOperation] at h
      | cons second tail =>
          cases tail with
          | nil =>
              simp only [evalRawOperation] at h
              split at h <;> cases value <;> simp_all
          | cons extra extras => simp [evalRawOperation] at h

def runtimeUpdatesUnique : RuntimeUpdates → Bool
  | [] => true
  | (field, _) :: rest =>
      !(rest.any fun update => update.1 == field) && runtimeUpdatesUnique rest

theorem runtimeUpdatesUnique_of_pairwise_fields (updates : RuntimeUpdates)
    (hDistinct : List.Pairwise (fun left right : String × RuntimeValue =>
      left.1 ≠ right.1) updates) : runtimeUpdatesUnique updates = true := by
  induction updates with
  | nil => rfl
  | cons head tail ih =>
      cases hDistinct with
      | cons hHeadTail hTail =>
          have hNoHead : (tail.any fun update => update.1 == head.1) = false := by
            apply List.any_eq_false.mpr
            intro update hMember hEqual
            have hNames : update.1 = head.1 := of_decide_eq_true hEqual
            exact hHeadTail update hMember hNames.symm
          simp [runtimeUpdatesUnique, hNoHead, ih hTail]

theorem runtimeUpdatesUnique_pairwise_fields (updates : RuntimeUpdates)
    (hUnique : runtimeUpdatesUnique updates = true) :
    List.Pairwise (fun left right : String × RuntimeValue => left.1 ≠ right.1) updates := by
  induction updates with
  | nil => simp
  | cons head tail ih =>
      simp only [runtimeUpdatesUnique, Bool.and_eq_true] at hUnique
      apply List.Pairwise.cons
      · intro update hUpdate hSame
        have hSameBool : (update.1 == head.1) = true := by simpa using hSame.symm
        have hAny : (tail.any fun next => next.1 == head.1) = true :=
          List.any_eq_true.mpr ⟨update, hUpdate, hSameBool⟩
        rw [hAny] at hUnique
        cases hUnique.1
      · exact ih hUnique.2

def mergeRuntimeUpdates (parts : List RuntimeUpdates) : Option RuntimeUpdates :=
  let updates := parts.flatten
  if runtimeUpdatesUnique updates then some updates else none

theorem mergeRuntimeUpdates_success_unique (parts : List RuntimeUpdates) (updates : RuntimeUpdates)
    (hMerge : mergeRuntimeUpdates parts = some updates) :
    runtimeUpdatesUnique updates = true := by
  change (if runtimeUpdatesUnique parts.flatten then some parts.flatten else none) =
    some updates at hMerge
  split at hMerge <;> simp_all

mutual
  def evalRawTerm : Nat → RuntimeEnvironment → RawExpr → Option RuntimeValue
    | 0, _, _ => none
    | n + 1, environment, expression =>
      match expression with
      | .name field => runtimeLookup environment field
      | .constant field => runtimeLookup environment field
      | .string value => some (.text value)
      | .integer value => some (.nat value)
      | .boolean value => some (.bool value)
      | .app opcode arguments => do
          let values ← arguments.toList.mapM (evalRawTerm n environment)
          evalRawOperation opcode values
      | .lambda _ _ => none
  termination_by fuel _ _ => fuel
  decreasing_by all_goals omega

  def evalRawActionCore : Nat → RuntimeEnvironment → RawExpr → Option RuntimeUpdates
    | 0, _, _ => none
    | n + 1, environment, expression =>
      match expression with
      | .lambda _ body => evalRawActionCore n environment body
      | .app "actionAll" arguments => do
          let updates ← arguments.toList.mapM (evalRawActionCore n environment)
          mergeRuntimeUpdates updates
      | .app "ite" arguments =>
          match arguments.toList with
          | [condition, yes, no] => do
              match ← evalRawTerm n environment condition with
              | .bool true => evalRawActionCore n environment yes
              | .bool false => evalRawActionCore n environment no
              | _ => none
          | _ => none
      | .app "assign" arguments =>
          match arguments.toList with
          | [.name field, value] => do
              let result ← evalRawTerm n environment value
              pure [(field, result)]
          | _ => none
      | guard =>
          match evalRawTerm n environment guard with
          | some (.bool true) => some []
          | _ => none
  termination_by fuel _ _ => fuel
  decreasing_by all_goals omega

end

/-- Running a singleton-`actionAll` wrapper around an assignment preserves
    its evaluated value at every nesting depth. This complements the static
    path/write extraction theorem above with an evaluator result theorem. -/
theorem evalRawActionCore_nested_actionAll_assign
    (depth rhsFuel : Nat) (environment : RuntimeEnvironment)
    (field : String) (rhs : RawExpr) (value : RuntimeValue)
    (hValue : evalRawTerm rhsFuel environment rhs = some value) :
    evalRawActionCore (rhsFuel + depth + 1) environment
      (nestRawActionAll depth (rawAssign field rhs)) = some [(field, value)] := by
  induction depth with
  | zero =>
      simp [nestRawActionAll, evalRawActionCore, rawAssign, rawApp, hValue]
  | succ depth ih =>
      simp only [nestRawActionAll, evalRawActionCore, RawExprList.toList,
        List.mapM_cons, List.mapM_nil]
      have hInner : evalRawActionCore (rhsFuel + (depth + 1)) environment
          (nestRawActionAll depth (rawAssign field rhs)) = some [(field, value)] := by
        have hFuel : rhsFuel + (depth + 1) = rhsFuel + depth + 1 := by omega
        rw [hFuel]
        exact ih
      simp [hInner, mergeRuntimeUpdates, runtimeUpdatesUnique]

/-- Coupled arbitrary-depth correspondence for the nested singleton control
    tree: the extractor preserves its source write, and a successful runtime
    execution produces that same write with the evaluated RHS value. -/
theorem nested_actionAll_path_runtime_correspondence
    (depth rhsFuel : Nat) (environment : RuntimeEnvironment)
    (field : String) (rhs : RawExpr) (value : RuntimeValue)
    (hValue : evalRawTerm rhsFuel environment rhs = some value) :
    rawActionPathAssignmentsFuel (depth + 1)
        (nestRawActionAll depth (rawAssign field rhs)) = [([], [(field, rhs)])] ∧
      evalRawActionCore (rhsFuel + depth + 1) environment
        (nestRawActionAll depth (rawAssign field rhs)) = some [(field, value)] := by
  exact ⟨rawActionPathAssignmentsFuel_nested_actionAll_assign depth field rhs,
    evalRawActionCore_nested_actionAll_assign depth rhsFuel environment field rhs value hValue⟩

/-- The finite action interpreter follows the selected `ite` branch exactly
    when its condition evaluates to Quint `true`. -/
theorem evalRawActionCore_ite_true (fuel : Nat) (environment : RuntimeEnvironment)
    (condition yes no : RawExpr)
    (hCondition : evalRawTerm fuel environment condition = some (.bool true)) :
    evalRawActionCore (fuel + 1) environment
      (rawApp "ite" [condition, yes, no]) =
        evalRawActionCore fuel environment yes := by
  simp [evalRawActionCore, rawApp, RawExprList.ofList, RawExprList.toList,
    hCondition]

/-- The false branch is selected only for a successful Boolean-false guard;
    missing and non-Boolean guard values do not become false implicitly. -/
theorem evalRawActionCore_ite_false (fuel : Nat) (environment : RuntimeEnvironment)
    (condition yes no : RawExpr)
    (hCondition : evalRawTerm fuel environment condition = some (.bool false)) :
    evalRawActionCore (fuel + 1) environment
      (rawApp "ite" [condition, yes, no]) =
        evalRawActionCore fuel environment no := by
  simp [evalRawActionCore, rawApp, RawExprList.ofList, RawExprList.toList,
    hCondition]

/-- A non-Boolean condition is rejected, rather than treated as an implicit
    false-branch selection. -/
theorem evalRawActionCore_ite_rejects_non_boolean_condition (fuel : Nat)
    (environment : RuntimeEnvironment) (condition yes no : RawExpr)
    (value : RuntimeValue)
    (hCondition : evalRawTerm fuel environment condition = some value)
    (hNotTrue : value ≠ .bool true) (hNotFalse : value ≠ .bool false) :
    evalRawActionCore (fuel + 1) environment
      (rawApp "ite" [condition, yes, no]) = none := by
  cases value with
  | nat n => simp [evalRawActionCore, rawApp, RawExprList.ofList,
      RawExprList.toList, hCondition]
  | bool b => cases b with
      | false => exact (hNotFalse rfl).elim
      | true => exact (hNotTrue rfl).elim
  | text s => simp [evalRawActionCore, rawApp, RawExprList.ofList,
      RawExprList.toList, hCondition]
  | sequence values => simp [evalRawActionCore, rawApp, RawExprList.ofList,
      RawExprList.toList, hCondition]
  | set values => simp [evalRawActionCore, rawApp, RawExprList.ofList,
      RawExprList.toList, hCondition]

/-- A successful conditional action necessarily executes the branch selected
    by its own evaluated condition. This extracts the branch premise from an
    interpreter result, so callers need not assume which branch ran. -/
theorem evalRawActionCore_ite_success_branch (fuel : Nat)
    (environment : RuntimeEnvironment) (condition yes no : RawExpr)
    (updates : RuntimeUpdates)
    (hRun : evalRawActionCore (fuel + 1) environment
      (rawApp "ite" [condition, yes, no]) = some updates) :
    (evalRawTerm fuel environment condition = some (.bool true) ∧
      evalRawActionCore fuel environment yes = some updates) ∨
    (evalRawTerm fuel environment condition = some (.bool false) ∧
      evalRawActionCore fuel environment no = some updates) := by
  cases hCondition : evalRawTerm fuel environment condition with
  | none => simp [evalRawActionCore, rawApp, RawExprList.ofList,
      RawExprList.toList, hCondition] at hRun
  | some value => cases value with
      | nat n => simp [evalRawActionCore, rawApp, RawExprList.ofList,
          RawExprList.toList, hCondition] at hRun
      | text s => simp [evalRawActionCore, rawApp, RawExprList.ofList,
          RawExprList.toList, hCondition] at hRun
      | sequence values => simp [evalRawActionCore, rawApp, RawExprList.ofList,
          RawExprList.toList, hCondition] at hRun
      | set values => simp [evalRawActionCore, rawApp, RawExprList.ofList,
          RawExprList.toList, hCondition] at hRun
      | bool b => cases b with
          | true =>
              have hBranch : evalRawActionCore fuel environment yes = some updates := by
                simpa [evalRawActionCore, rawApp, RawExprList.ofList,
                  RawExprList.toList, hCondition] using hRun
              exact Or.inl ⟨rfl, hBranch⟩
          | false =>
              have hBranch : evalRawActionCore fuel environment no = some updates := by
                simpa [evalRawActionCore, rawApp, RawExprList.ofList,
                  RawExprList.toList, hCondition] using hRun
              exact Or.inr ⟨rfl, hBranch⟩

/-- A successful ordinary guard node has exactly the semantics used by the
    action-tree path summary: it returns no writes and its predicate evaluates
    to Boolean true with the predecessor fuel. -/
theorem evalRawActionCore_safe_guard_success (fuel : Nat)
    (environment : RuntimeEnvironment) (predicate : RawExpr) (updates : RuntimeUpdates)
    (hSafe : rawFiniteGuardSyntaxSafe predicate = true)
    (hRun : evalRawActionCore (fuel + 1) environment predicate = some updates) :
    evalRawTerm fuel environment predicate = some (.bool true) ∧ updates = [] := by
  cases fuel with
  | zero =>
      cases predicate with
      | name _ => simp [evalRawActionCore, evalRawTerm] at hRun
      | constant _ => simp [evalRawActionCore, evalRawTerm] at hRun
      | string _ => simp [evalRawActionCore, evalRawTerm] at hRun
      | integer _ => simp [evalRawActionCore, evalRawTerm] at hRun
      | boolean _ => simp [evalRawActionCore, evalRawTerm] at hRun
      | lambda _ _ => simp [rawFiniteGuardSyntaxSafe] at hSafe
      | app opcode arguments =>
          have hOps : opcode != "actionAll" && opcode != "ite" && opcode != "assign" := by
            simpa [rawFiniteGuardSyntaxSafe] using hSafe
          have hNotAll : opcode ≠ "actionAll" := by
            intro hEq; subst opcode; simp at hOps
          have hNotIte : opcode ≠ "ite" := by
            intro hEq; subst opcode; simp at hOps
          have hNotAssign : opcode ≠ "assign" := by
            intro hEq; subst opcode; simp at hOps
          simp [evalRawActionCore, evalRawTerm, hNotAll, hNotIte, hNotAssign] at hRun
  | succ fuel =>
      cases predicate with
      | name name =>
          cases hLookup : runtimeLookup environment name with
          | none => simp [evalRawActionCore, evalRawTerm, hLookup] at hRun
          | some value =>
              cases value with
              | bool flag => cases flag <;> simp_all [evalRawActionCore, evalRawTerm]
              | _ => simp_all [evalRawActionCore, evalRawTerm]
      | constant name =>
          cases hLookup : runtimeLookup environment name with
          | none => simp [evalRawActionCore, evalRawTerm, hLookup] at hRun
          | some value =>
              cases value with
              | bool flag => cases flag <;> simp_all [evalRawActionCore, evalRawTerm]
              | _ => simp_all [evalRawActionCore, evalRawTerm]
      | string value => simp [evalRawActionCore, evalRawTerm] at hRun
      | integer value => simp [evalRawActionCore, evalRawTerm] at hRun
      | boolean value => cases value <;> simp_all [evalRawActionCore, evalRawTerm]
      | lambda _ _ => simp [rawFiniteGuardSyntaxSafe] at hSafe
      | app opcode arguments =>
          have hOps : opcode != "actionAll" && opcode != "ite" && opcode != "assign" := by
            simpa [rawFiniteGuardSyntaxSafe] using hSafe
          have hNotAll : opcode ≠ "actionAll" := by
            intro hEq
            subst opcode
            simp at hOps
          have hNotIte : opcode ≠ "ite" := by
            intro hEq
            subst opcode
            simp at hOps
          have hNotAssign : opcode ≠ "assign" := by
            intro hEq
            subst opcode
            simp at hOps
          simp [evalRawActionCore, hNotAll, hNotIte, hNotAssign] at hRun
          cases hTerm : evalRawTerm (fuel + 1) environment (.app opcode arguments) with
          | none => simp [hTerm] at hRun
          | some value => cases value with
            | nat n => simp [hTerm] at hRun
            | text text => simp [hTerm] at hRun
            | sequence values => simp [hTerm] at hRun
            | set values => simp [hTerm] at hRun
            | bool value => cases value with
                | false => simp [hTerm] at hRun
                | true =>
                    simp [hTerm] at hRun
                    cases hRun
                    exact ⟨rfl, rfl⟩

def RawActionPathGuardsHold (environment : RuntimeEnvironment)
    (path : List RawExpr) : Prop :=
  ∀ predicate, predicate ∈ path →
    ∃ fuel, evalRawTerm fuel environment predicate = some (.bool true)

/-- Each write selected on a finite action path is evaluated in the original
    environment and appears with that value in the successful update batch.
    The term fuel is existential because nesting under `actionAll` and `ite`
    consumes different amounts of interpreter fuel. -/
def RawActionWritesEvaluate (environment : RuntimeEnvironment)
    (writes : List (String × RawExpr)) (updates : RuntimeUpdates) : Prop :=
  (∀ field rhs, (field, rhs) ∈ writes →
    ∃ value termFuel,
      evalRawTerm termFuel environment rhs = some value ∧
      (field, value) ∈ updates) ∧
  (∀ field value, (field, value) ∈ updates →
    ∃ rhs termFuel,
      (field, rhs) ∈ writes ∧
      evalRawTerm termFuel environment rhs = some value)

theorem RawActionPathGuardsHold.append {environment : RuntimeEnvironment}
    {left right : List RawExpr}
    (hLeft : RawActionPathGuardsHold environment left)
    (hRight : RawActionPathGuardsHold environment right) :
    RawActionPathGuardsHold environment (left ++ right) := by
  intro predicate hMember
  simp only [List.mem_append] at hMember
  rcases hMember with hLeftMember | hRightMember
  · exact hLeft predicate hLeftMember
  · exact hRight predicate hRightMember

theorem evalRawTerm_rawNot_true_of_false (fuel : Nat)
    (environment : RuntimeEnvironment) (condition : RawExpr)
    (hCondition : evalRawTerm fuel environment condition = some (.bool false)) :
    evalRawTerm (fuel + 1) environment (rawNot condition) = some (.bool true) := by
  simp [rawNot, rawApp, evalRawTerm, evalRawOperation,
    RawExprList.ofList, RawExprList.toList, hCondition]

private theorem list_mapM_some_input_mem {α β : Type} (f : α → Option β)
    (inputs : List α) (outputs : List β)
    (hMap : inputs.mapM f = some outputs) :
    ∀ input, input ∈ inputs → ∃ output, output ∈ outputs ∧ f input = some output := by
  induction inputs generalizing outputs with
  | nil => simp only [List.mapM_nil] at hMap; cases hMap; simp
  | cons head tail ih =>
      simp only [List.mapM_cons] at hMap
      cases hHead : f head with
      | none => simp [hHead] at hMap
      | some headOutput =>
          cases hTail : tail.mapM f with
          | none => simp [hHead, hTail] at hMap
          | some tailOutputs =>
              have hOutputs : headOutput :: tailOutputs = outputs := by
                simpa [hHead, hTail] using hMap
              cases hOutputs
              intro input hInput
              rcases List.mem_cons.mp hInput with hHeadInput | hTailInput
              · subst input
                exact ⟨headOutput, by simp, hHead⟩
              · obtain ⟨output, hOutput, hDecode⟩ :=
                  ih tailOutputs hTail input hTailInput
                exact ⟨output, by simp [hOutput], hDecode⟩

private theorem rawFiniteActionTreeList_success_path_member
    (fuel : Nat) (environment : RuntimeEnvironment)
    (actions : List RawFiniteActionTree) (parts : List RuntimeUpdates)
    (hMap : List.mapM (evalRawActionCore fuel environment)
      (actions.map RawFiniteActionTree.toRawExpr) = some parts)
    (hChild : ∀ action, action ∈ actions → ∀ updates,
      evalRawActionCore fuel environment action.toRawExpr = some updates →
      ∃ path writes,
        (path, writes) ∈ rawActionPathAssignmentsFuel fuel action.toRawExpr ∧
        RawActionPathGuardsHold environment path ∧
        RawActionWritesEvaluate environment writes updates) :
    ∃ path writes,
      (path, writes) ∈ rawArgsActionPathAssignmentsFuel (fuel + 1)
        (RawExprList.ofList (actions.map RawFiniteActionTree.toRawExpr)) ∧
      RawActionPathGuardsHold environment path ∧
      RawActionWritesEvaluate environment writes parts.flatten := by
  induction actions generalizing parts with
  | nil =>
      simp only [List.map_nil, List.mapM_nil] at hMap
      cases hMap
      refine ⟨[], [], ?_, ?_, ?_⟩
      change ([], []) ∈ [([], [])]
      simp
      · intro predicate hPredicate
        simp at hPredicate
      · constructor
        · intro field rhs hWrite
          simp at hWrite
        · intro field value hUpdate
          simp at hUpdate
  | cons head tail ih =>
      simp only [List.map_cons, List.mapM_cons] at hMap
      cases hHead : evalRawActionCore fuel environment head.toRawExpr with
      | none => simp [hHead] at hMap
      | some headUpdates =>
          cases hTail : List.mapM (evalRawActionCore fuel environment)
              (tail.map RawFiniteActionTree.toRawExpr) with
          | none => simp [hHead, hTail] at hMap
          | some tailParts =>
              have hParts : headUpdates :: tailParts = parts := by
                simpa [hHead, hTail] using hMap
              cases hParts
              obtain ⟨headPath, headWrites, hHeadPath, hHeadHolds, hHeadValues⟩ :=
                hChild head (by simp) headUpdates hHead
              have hChildTail : ∀ action, action ∈ tail → ∀ updates,
                  evalRawActionCore fuel environment action.toRawExpr = some updates →
                  ∃ path writes,
                    (path, writes) ∈ rawActionPathAssignmentsFuel fuel action.toRawExpr ∧
                    RawActionPathGuardsHold environment path ∧
                    RawActionWritesEvaluate environment writes updates := by
                intro action hMember updates hRun
                exact hChild action (by simp [hMember]) updates hRun
              obtain ⟨tailPath, tailWrites, hTailPath, hTailHolds, hTailValues⟩ :=
                ih tailParts hTail hChildTail
              refine ⟨headPath ++ tailPath, headWrites ++ tailWrites, ?_, ?_, ?_⟩
              ·
                change (headPath ++ tailPath, headWrites ++ tailWrites) ∈
                  combineActionPathAssignments
                    (rawActionPathAssignmentsFuel fuel head.toRawExpr)
                    (rawArgsActionPathAssignmentsFuel (fuel + 1)
                      (RawExprList.ofList (tail.map RawFiniteActionTree.toRawExpr)))
                unfold combineActionPathAssignments
                apply List.mem_flatMap.mpr
                refine ⟨(headPath, headWrites), hHeadPath, ?_⟩
                apply List.mem_map.mpr
                exact ⟨(tailPath, tailWrites), hTailPath, rfl⟩
              · exact RawActionPathGuardsHold.append hHeadHolds hTailHolds
              · constructor
                · intro field rhs hWrite
                  simp only [List.mem_append] at hWrite
                  rcases hWrite with hHeadWrite | hTailWrite
                  · obtain ⟨value, termFuel, hValue, hUpdate⟩ :=
                      hHeadValues.1 field rhs hHeadWrite
                    refine ⟨value, termFuel, hValue, ?_⟩
                    apply List.mem_flatten.mpr
                    exact ⟨headUpdates, by simp, hUpdate⟩
                  · obtain ⟨value, termFuel, hValue, hUpdate⟩ :=
                      hTailValues.1 field rhs hTailWrite
                    obtain ⟨component, hComponent, hUpdateComponent⟩ :=
                      List.mem_flatten.mp hUpdate
                    refine ⟨value, termFuel, hValue, ?_⟩
                    apply List.mem_flatten.mpr
                    exact ⟨component, by simp [hComponent], hUpdateComponent⟩
                · intro field value hUpdate
                  change (field, value) ∈ headUpdates ++ tailParts.flatten at hUpdate
                  rcases List.mem_append.mp hUpdate with hHeadUpdate | hTailUpdate
                  · obtain ⟨rhs, termFuel, hWrite, hValue⟩ :=
                      hHeadValues.2 field value hHeadUpdate
                    exact ⟨rhs, termFuel, List.mem_append_left _ hWrite, hValue⟩
                  · obtain ⟨rhs, termFuel, hWrite, hValue⟩ :=
                      hTailValues.2 field value hTailUpdate
                    exact ⟨rhs, termFuel, List.mem_append_right _ hWrite, hValue⟩

/-- If a finite decoded action tree executes successfully, some extracted
    path/write pair belongs to its static summary. Conditional nodes contribute
    only the branch actually taken; actionAll combines successful component
    paths in source order. -/
theorem rawFiniteActionTree_success_path_member (tree : RawFiniteActionTree) :
    ∀ fuel environment updates, tree.height + 1 ≤ fuel → tree.syntaxSafe = true →
      evalRawActionCore fuel environment tree.toRawExpr = some updates →
      ∃ path writes,
        (path, writes) ∈ rawActionPathAssignmentsFuel fuel tree.toRawExpr ∧
        RawActionPathGuardsHold environment path ∧
        RawActionWritesEvaluate environment writes updates := by
  intro fuel
  induction fuel generalizing tree with
  | zero => intro environment updates hHeight _ hRun; omega
  | succ fuel ih =>
      intro environment updates hHeight hSafe hRun
      cases tree with
      | guard predicate =>
          have hGuardRun : evalRawActionCore (fuel + 1) environment predicate =
              some updates := by
            simpa [RawFiniteActionTree.toRawExpr] using hRun
          obtain ⟨hPredicate, _hUpdates⟩ :=
            evalRawActionCore_safe_guard_success fuel environment predicate updates
              (by simpa [RawFiniteActionTree.syntaxSafe] using hSafe) hGuardRun
          refine ⟨[predicate], [], ?_, ?_, ?_⟩
          · cases predicate with
            | name _ => simp [RawFiniteActionTree.toRawExpr, rawActionPathAssignmentsFuel]
            | constant _ => simp [RawFiniteActionTree.toRawExpr, rawActionPathAssignmentsFuel]
            | string _ => simp [RawFiniteActionTree.toRawExpr, rawActionPathAssignmentsFuel]
            | integer _ => simp [RawFiniteActionTree.toRawExpr, rawActionPathAssignmentsFuel]
            | boolean _ => simp [RawFiniteActionTree.toRawExpr, rawActionPathAssignmentsFuel]
            | lambda _ _ => simp [RawFiniteActionTree.syntaxSafe,
                rawFiniteGuardSyntaxSafe] at hSafe
            | app opcode arguments =>
                have hOps : opcode != "actionAll" && opcode != "ite" && opcode != "assign" := by
                  simpa [RawFiniteActionTree.syntaxSafe, rawFiniteGuardSyntaxSafe] using hSafe
                have hNotAll : opcode ≠ "actionAll" := by
                  intro hEq; subst opcode; simp at hOps
                have hNotIte : opcode ≠ "ite" := by
                  intro hEq; subst opcode; simp at hOps
                have hNotAssign : opcode ≠ "assign" := by
                  intro hEq; subst opcode; simp at hOps
                simp [RawFiniteActionTree.toRawExpr, rawActionPathAssignmentsFuel,
                  hNotAll, hNotIte, hNotAssign]
          · intro candidate hMember
            simp only [List.mem_singleton] at hMember
            subst candidate
            exact ⟨fuel, hPredicate⟩
          · constructor
            · intro field rhs hWrite
              simp at hWrite
            · intro field value hUpdate
              rw [_hUpdates] at hUpdate
              simp at hUpdate
      | assign field rhs =>
          refine ⟨[], [(field, rhs)], ?_, ?_, ?_⟩
          · simp [RawFiniteActionTree.toRawExpr, rawActionPathAssignmentsFuel,
              rawAssign, rawApp, RawExprList.ofList]
          · intro predicate hMember
            simp at hMember
          · constructor
            · intro writeField writeRhs hWrite
              simp only [List.mem_singleton] at hWrite
              cases hWrite
              cases hValue : evalRawTerm fuel environment rhs with
              | none => simp [RawFiniteActionTree.toRawExpr, rawAssign, rawApp,
                  evalRawActionCore, RawExprList.ofList, RawExprList.toList, hValue] at hRun
              | some value =>
                  have hUpdates : updates = [(field, value)] := by
                    simpa [RawFiniteActionTree.toRawExpr, rawAssign, rawApp,
                      evalRawActionCore, RawExprList.ofList, RawExprList.toList,
                      hValue] using hRun.symm
                  refine ⟨value, fuel, hValue, ?_⟩
                  rw [hUpdates]
                  simp
            · intro updateField value hUpdate
              cases hValue : evalRawTerm fuel environment rhs with
              | none => simp [RawFiniteActionTree.toRawExpr, rawAssign, rawApp,
                  evalRawActionCore, RawExprList.ofList, RawExprList.toList,
                  hValue] at hRun
              | some rhsValue =>
                  have hUpdates : updates = [(field, rhsValue)] := by
                    simpa [RawFiniteActionTree.toRawExpr, rawAssign, rawApp,
                      evalRawActionCore, RawExprList.ofList, RawExprList.toList,
                      hValue] using hRun.symm
                  rw [hUpdates] at hUpdate
                  simp only [List.mem_singleton] at hUpdate
                  have hField : updateField = field := congrArg Prod.fst hUpdate
                  have hResult : value = rhsValue := congrArg Prod.snd hUpdate
                  subst updateField
                  subst value
                  exact ⟨rhs, fuel, by simp, hValue⟩
      | sequence actions =>
          simp only [RawFiniteActionTree.syntaxSafe] at hSafe
          have hMax : actions.foldl (fun height action => max height action.height) 0 + 1 ≤ fuel := by
            simp [RawFiniteActionTree.height] at hHeight
            omega
          have hFold : actions.foldl (fun height action => max height action.height) 0 ≤ fuel - 1 := by
            omega
          have hChild : ∀ action, action ∈ actions → ∀ childUpdates,
              evalRawActionCore fuel environment action.toRawExpr = some childUpdates →
              ∃ path writes,
              (path, writes) ∈ rawActionPathAssignmentsFuel fuel action.toRawExpr ∧
              RawActionPathGuardsHold environment path ∧
              RawActionWritesEvaluate environment writes childUpdates := by
            intro action hMember childUpdates hChildRun
            have hActionHeight : action.height + 1 ≤ fuel := by
              have hAction := rawFiniteActionTree_paths_member_le
                0 (fuel - 1) actions hFold action hMember
              omega
            have hActionSafe := List.all_eq_true.mp hSafe action hMember
            exact ih action environment childUpdates hActionHeight hActionSafe hChildRun
          have hRun' : (List.mapM (evalRawActionCore fuel environment)
              (actions.map RawFiniteActionTree.toRawExpr)).bind mergeRuntimeUpdates =
              some updates := by
            simpa [RawFiniteActionTree.toRawExpr, rawApp,
              RawExprList.ofList, evalRawActionCore] using hRun
          cases hParts : List.mapM (evalRawActionCore fuel environment)
              (actions.map RawFiniteActionTree.toRawExpr) with
          | none => simp [hParts] at hRun'
          | some parts =>
              have hList := rawFiniteActionTreeList_success_path_member fuel
                environment actions parts hParts hChild
              obtain ⟨path, writes, hPath, hHolds, hValues⟩ := hList
              refine ⟨path, writes, ?_, hHolds, ?_⟩
              simpa [RawFiniteActionTree.toRawExpr, rawApp,
                rawActionPathAssignmentsFuel, RawExprList.ofList] using hPath
              have hMerge : mergeRuntimeUpdates parts = some updates := by
                simpa [hParts] using hRun'
              have hFlatten : parts.flatten = updates := by
                change (if runtimeUpdatesUnique parts.flatten then
                  some parts.flatten else none) = some updates at hMerge
                split at hMerge <;> simp_all
              constructor
              · intro writeField writeRhs hWrite
                obtain ⟨value, termFuel, hValue, hUpdate⟩ :=
                  hValues.1 writeField writeRhs hWrite
                exact ⟨value, termFuel, hValue, hFlatten ▸ hUpdate⟩
              · intro field value hUpdate
                have hFlatUpdate : (field, value) ∈ parts.flatten := by
                  rw [hFlatten]
                  exact hUpdate
                exact hValues.2 field value hFlatUpdate
      | branch condition yes no =>
          have hSafeParts : yes.syntaxSafe = true ∧ no.syntaxSafe = true := by
            simpa [RawFiniteActionTree.syntaxSafe, Bool.and_eq_true] using hSafe
          have hSelected := evalRawActionCore_ite_success_branch fuel environment
            condition yes.toRawExpr no.toRawExpr updates (by
              simpa [RawFiniteActionTree.toRawExpr, rawApp,
                RawExprList.ofList] using hRun)
          rcases hSelected with ⟨_hCondition, hYesRun⟩ | ⟨_hCondition, hNoRun⟩
          · obtain ⟨path, writes, hPath, hHolds, hValues⟩ :=
              ih yes environment updates
                (by simp [RawFiniteActionTree.height] at hHeight; omega)
                hSafeParts.1 hYesRun
            refine ⟨condition :: path, writes, ?_, ?_, hValues⟩
            simp only [RawFiniteActionTree.toRawExpr, rawApp,
              rawActionPathAssignmentsFuel, RawExprList.ofList]
            change (condition :: path, writes) ∈
              ((rawActionPathAssignmentsFuel fuel yes.toRawExpr).map
                fun (guards, assignments) => (condition :: guards, assignments)) ++
              ((rawActionPathAssignmentsFuel fuel no.toRawExpr).map
                fun (guards, assignments) => (rawNot condition :: guards, assignments))
            apply List.mem_append_left
            apply List.mem_map.mpr
            exact ⟨(path, writes), hPath, rfl⟩
            · intro predicate hMember
              simp only [List.mem_cons] at hMember
              rcases hMember with hConditionMember | hPathMember
              · subst predicate
                exact ⟨fuel, _hCondition⟩
              · exact hHolds predicate hPathMember

          · obtain ⟨path, writes, hPath, hHolds, hValues⟩ :=
              ih no environment updates
                (by simp [RawFiniteActionTree.height] at hHeight; omega)
                hSafeParts.2 hNoRun
            refine ⟨rawNot condition :: path, writes, ?_, ?_, hValues⟩
            simp only [RawFiniteActionTree.toRawExpr, rawApp,
              rawActionPathAssignmentsFuel, RawExprList.ofList]
            change (rawNot condition :: path, writes) ∈
              ((rawActionPathAssignmentsFuel fuel yes.toRawExpr).map
                fun (guards, assignments) => (condition :: guards, assignments)) ++
              ((rawActionPathAssignmentsFuel fuel no.toRawExpr).map
                fun (guards, assignments) => (rawNot condition :: guards, assignments))
            apply List.mem_append_right
            apply List.mem_map.mpr
            exact ⟨(path, writes), hPath, rfl⟩
            · intro predicate hMember
              simp only [List.mem_cons] at hMember
              rcases hMember with hConditionMember | hPathMember
              · subst predicate
                exact ⟨fuel + 1,
                  evalRawTerm_rawNot_true_of_false fuel environment condition _hCondition⟩
              · exact hHolds predicate hPathMember

/-- Every successful execution of the finite action-tree grammar produces a
    field-unique update batch. Sequences inherit the runtime `actionAll`
    merge check, while conditionals preserve the uniqueness of the selected
    branch. This rules out order-dependent writes in the supported subset. -/
theorem rawFiniteActionTree_success_updates_unique (tree : RawFiniteActionTree) :
    ∀ fuel environment updates, tree.height + 1 ≤ fuel →
      tree.syntaxSafe = true →
      evalRawActionCore fuel environment tree.toRawExpr = some updates →
      runtimeUpdatesUnique updates = true := by
  intro fuel
  induction fuel generalizing tree with
  | zero => intro environment updates hHeight _ hRun; omega
  | succ fuel ih =>
      intro environment updates hHeight hSafe hRun
      cases tree with
      | guard predicate =>
          have hGuardRun : evalRawActionCore (fuel + 1) environment predicate =
              some updates := by
            simpa [RawFiniteActionTree.toRawExpr] using hRun
          obtain ⟨_hPredicate, hUpdates⟩ :=
            evalRawActionCore_safe_guard_success fuel environment predicate updates
              (by simpa [RawFiniteActionTree.syntaxSafe] using hSafe) hGuardRun
          simp [hUpdates, runtimeUpdatesUnique]
      | assign field rhs =>
          have hAssign : updates = [(field, (evalRawTerm fuel environment rhs).getD (.nat 0))] := by
            cases hValue : evalRawTerm fuel environment rhs with
            | none => simp [RawFiniteActionTree.toRawExpr, rawAssign, rawApp,
                evalRawActionCore, hValue] at hRun
            | some value =>
                have hEq : updates = [(field, value)] := by
                  simpa [RawFiniteActionTree.toRawExpr, rawAssign, rawApp,
                    evalRawActionCore, hValue] using hRun.symm
                simpa [hValue] using hEq
          rw [hAssign]
          simp [runtimeUpdatesUnique]
      | sequence actions =>
          simp only [RawFiniteActionTree.syntaxSafe] at hSafe
          have hFold : actions.foldl (fun height action => max height action.height) 0 ≤ fuel := by
            simp [RawFiniteActionTree.height] at hHeight
            omega
          have hFoldPred : actions.foldl (fun height action => max height action.height) 0 ≤ fuel - 1 := by
            simp [RawFiniteActionTree.height] at hHeight
            omega
          have hFuelPos : 0 < fuel := by
            simp [RawFiniteActionTree.height] at hHeight
            omega
          have hChild : ∀ action, action ∈ actions → ∀ childUpdates,
              evalRawActionCore fuel environment action.toRawExpr = some childUpdates →
              runtimeUpdatesUnique childUpdates = true := by
            intro action hMember childUpdates hChildRun
            have hActionBound := rawFiniteActionTree_paths_member_le
              0 (fuel - 1) actions hFoldPred action hMember
            have hActionSafe := List.all_eq_true.mp hSafe action hMember
            exact ih action environment childUpdates (by omega) hActionSafe hChildRun
          have hRun' : (List.mapM (evalRawActionCore fuel environment)
              (actions.map RawFiniteActionTree.toRawExpr)).bind mergeRuntimeUpdates =
              some updates := by
            simpa [RawFiniteActionTree.toRawExpr, rawApp,
              RawExprList.ofList, evalRawActionCore] using hRun
          cases hParts : List.mapM (evalRawActionCore fuel environment)
              (actions.map RawFiniteActionTree.toRawExpr) with
          | none => simp [hParts] at hRun'
          | some parts =>
              have hMerge : mergeRuntimeUpdates parts = some updates := by
                simpa [hParts] using hRun'
              exact mergeRuntimeUpdates_success_unique parts updates hMerge
      | branch condition yes no =>
          have hSafeParts : yes.syntaxSafe = true ∧ no.syntaxSafe = true := by
            simpa [RawFiniteActionTree.syntaxSafe, Bool.and_eq_true] using hSafe
          have hSelected := evalRawActionCore_ite_success_branch fuel environment
            condition yes.toRawExpr no.toRawExpr updates (by
              simpa [RawFiniteActionTree.toRawExpr, rawApp,
                RawExprList.ofList] using hRun)
          rcases hSelected with ⟨_hCondition, hYesRun⟩ | ⟨_hCondition, hNoRun⟩
          · exact ih yes environment updates
              (by simp [RawFiniteActionTree.height] at hHeight; omega)
              hSafeParts.1 hYesRun
          · exact ih no environment updates
              (by simp [RawFiniteActionTree.height] at hHeight; omega)
              hSafeParts.2 hNoRun


/-- For every finite binary tree of `ite` nodes with assignment leaves, a
    successful runtime execution selects a corresponding guard path in the
    static path/write extractor. The extracted leaf RHS evaluates in the same
    pre-state and its value is exactly the emitted runtime update. -/
theorem rawSingleWriteTree_success_path_correspondence (tree : RawSingleWriteTree) :
    ∀ fuel environment updates, tree.height < fuel →
      evalRawActionCore fuel environment tree.toRawExpr = some updates →
      ∃ path field rhs value evalFuel,
        fuel = evalFuel + path.length + 1 ∧
        (path, [(field, rhs)]) ∈
          rawActionPathAssignmentsFuel fuel tree.toRawExpr ∧
        evalRawTerm evalFuel environment rhs = some value ∧
        updates = [(field, value)] := by
  induction tree with
  | assign field rhs =>
      intro fuel environment updates hHeight hRun
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases hValue : evalRawTerm fuel environment rhs with
          | none => simp [RawSingleWriteTree.toRawExpr, rawAssign, rawApp,
              evalRawActionCore, RawExprList.ofList, RawExprList.toList, hValue] at hRun
          | some value =>
              have hUpdates : updates = [(field, value)] := by
                simpa [RawSingleWriteTree.toRawExpr, rawAssign, rawApp,
                  evalRawActionCore, RawExprList.ofList, RawExprList.toList,
                  hValue] using hRun.symm
              refine ⟨[], field, rhs, value, fuel, ?_, ?_, hValue, hUpdates⟩
              · simp
              · change ([], [(field, rhs)]) ∈ [([], [(field, rhs)])]
                simp
  | @branch condition yes no ihYes ihNo =>
      intro fuel environment updates hHeight hRun
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hHeight' : max yes.height no.height + 1 < fuel + 1 := by
            simpa [RawSingleWriteTree.height] using hHeight
          have hMaxHeight : max yes.height no.height < fuel := by omega
          have hYesHeight : yes.height < fuel :=
            Nat.lt_of_le_of_lt (Nat.le_max_left yes.height no.height) hMaxHeight
          have hNoHeight : no.height < fuel :=
            Nat.lt_of_le_of_lt (Nat.le_max_right yes.height no.height) hMaxHeight
          have hSelected := evalRawActionCore_ite_success_branch fuel environment condition
            yes.toRawExpr no.toRawExpr updates (by
              simpa [RawSingleWriteTree.toRawExpr] using hRun)
          rcases hSelected with ⟨hCondition, hYesRun⟩ | ⟨hCondition, hNoRun⟩
          · obtain ⟨path, field, rhs, value, evalFuel, hFuel, hMember, hValue, hUpdates⟩ :=
              ihYes fuel environment updates hYesHeight hYesRun
            refine ⟨condition :: path, field, rhs, value, evalFuel, ?_, ?_, hValue,
              hUpdates⟩
            · simp [List.length_cons] at hFuel ⊢
              omega
            · change (condition :: path, [(field, rhs)]) ∈
                ((rawActionPathAssignmentsFuel fuel yes.toRawExpr).map
                  fun (guards, writes) => (condition :: guards, writes)) ++
                ((rawActionPathAssignmentsFuel fuel no.toRawExpr).map
                  fun (guards, writes) =>
                    (rawNot condition :: guards, writes))
              apply List.mem_append_left
              apply List.mem_map.mpr
              exact ⟨(path, [(field, rhs)]), hMember, by simp⟩
          · obtain ⟨path, field, rhs, value, evalFuel, hFuel, hMember, hValue, hUpdates⟩ :=
              ihNo fuel environment updates hNoHeight hNoRun
            refine ⟨rawNot condition :: path, field, rhs, value, evalFuel, ?_, ?_,
              hValue, hUpdates⟩
            · simp [List.length_cons] at hFuel ⊢
              omega
            · change (rawNot condition :: path, [(field, rhs)]) ∈
                ((rawActionPathAssignmentsFuel fuel yes.toRawExpr).map
                  fun (guards, writes) => (condition :: guards, writes)) ++
                ((rawActionPathAssignmentsFuel fuel no.toRawExpr).map
                  fun (guards, writes) =>
                    (rawNot condition :: guards, writes))
              apply List.mem_append_right
              apply List.mem_map.mpr
              exact ⟨(path, [(field, rhs)]), hMember, by
                simp [rawNot, rawApp, RawExprList.ofList]⟩


/-- A nested true-edge chain retains the exact selected guard path in the
    path/write extraction. Each outer conditional contributes its guard in
    front of the recursively selected path. -/
theorem rawActionPathAssignmentsFuel_nestRawIteTrue_member
    (depth : Nat) (condition : RawExpr) (field : String) (rhs : RawExpr) :
    (List.replicate depth condition, [(field, rhs)]) ∈
      rawActionPathAssignmentsFuel (depth + 1)
        (nestRawIteTrue depth condition (rawAssign field rhs)) := by
  induction depth with
  | zero =>
      change ([], [(field, rhs)]) ∈ [([], [(field, rhs)])]
      simp
  | succ depth ih =>
      simp only [nestRawIteTrue, rawApp, RawExprList.ofList,
        rawActionPathAssignmentsFuel]
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨(List.replicate depth condition, [(field, rhs)]), ih, ?_⟩
      simp [List.replicate_succ]

/-- If a condition evaluates to true at every remaining fuel, running the
    nested true-edge chain reaches its assignment leaf and preserves its RHS
    value. -/
theorem evalRawActionCore_nestRawIteTrue_assign
    (depth rhsFuel : Nat) (environment : RuntimeEnvironment)
    (condition : RawExpr) (field : String) (rhs : RawExpr)
    (value : RuntimeValue)
    (hCondition : ∀ fuel, rhsFuel ≤ fuel →
      evalRawTerm fuel environment condition = some (.bool true))
    (hValue : evalRawTerm rhsFuel environment rhs = some value) :
    evalRawActionCore (rhsFuel + depth + 1) environment
      (nestRawIteTrue depth condition (rawAssign field rhs)) = some [(field, value)] := by
  induction depth with
  | zero =>
      simp [nestRawIteTrue, evalRawActionCore, rawAssign, rawApp, hValue]
  | succ depth ih =>
      have hOuterFuel : rhsFuel + (depth + 1) + 1 = (rhsFuel + depth + 1) + 1 := by omega
      rw [hOuterFuel]
      change evalRawActionCore ((rhsFuel + depth + 1) + 1) environment
        (rawApp "ite" [condition, nestRawIteTrue depth condition (rawAssign field rhs),
          rawAssign field rhs]) = some [(field, value)]
      rw [evalRawActionCore_ite_true (rhsFuel + depth + 1) environment condition
        (nestRawIteTrue depth condition (rawAssign field rhs))
        (rawAssign field rhs) (hCondition (rhsFuel + depth + 1) (by omega))]
      exact ih

/-- The extractor/runtime path relation for an arbitrarily deep conditional
    chain: the all-true guard sequence is present and execution reaches the
    corresponding assignment value. -/
theorem nested_ite_path_runtime_correspondence
    (depth rhsFuel : Nat) (environment : RuntimeEnvironment)
    (condition : RawExpr) (field : String) (rhs : RawExpr)
    (value : RuntimeValue)
    (hCondition : ∀ fuel, rhsFuel ≤ fuel →
      evalRawTerm fuel environment condition = some (.bool true))
    (hValue : evalRawTerm rhsFuel environment rhs = some value) :
    (List.replicate depth condition, [(field, rhs)]) ∈
        rawActionPathAssignmentsFuel (depth + 1)
          (nestRawIteTrue depth condition (rawAssign field rhs)) ∧
      evalRawActionCore (rhsFuel + depth + 1) environment
        (nestRawIteTrue depth condition (rawAssign field rhs)) = some [(field, value)] := by
  exact ⟨rawActionPathAssignmentsFuel_nestRawIteTrue_member depth condition field rhs,
    evalRawActionCore_nestRawIteTrue_assign depth rhsFuel environment condition field rhs
      value hCondition hValue⟩

/-- Concrete specialization for a literal true condition. A successful RHS
    evaluation guarantees positive fuel, so the condition is defined at every
    test performed by the nested chain. -/
theorem nested_ite_literal_true_path_runtime_correspondence
    (depth rhsFuel : Nat) (environment : RuntimeEnvironment)
    (field : String) (rhs : RawExpr) (value : RuntimeValue)
    (hValue : evalRawTerm rhsFuel environment rhs = some value) :
    (List.replicate depth (.boolean true), [(field, rhs)]) ∈
        rawActionPathAssignmentsFuel (depth + 1)
          (nestRawIteTrue depth (.boolean true) (rawAssign field rhs)) ∧
      evalRawActionCore (rhsFuel + depth + 1) environment
        (nestRawIteTrue depth (.boolean true) (rawAssign field rhs)) = some [(field, value)] := by
  have hFuelPositive : 0 < rhsFuel := by
    cases rhsFuel with
    | zero => simp [evalRawTerm] at hValue
    | succ fuel => omega
  have hCondition : ∀ fuel, rhsFuel ≤ fuel →
      evalRawTerm fuel environment (.boolean true) = some (.bool true) := by
    intro fuel _
    cases fuel with
    | zero => omega
    | succ fuel => simp [evalRawTerm]
  exact nested_ite_path_runtime_correspondence depth rhsFuel environment
    (.boolean true) field rhs value hCondition hValue

/-- Any finite mixed true/false branch sequence is present as the exact
    ordered guard path in the path/write extractor. -/
theorem rawActionPathAssignmentsFuel_nestRawIteDecisions_member
    (decisions : List (RawExpr × Bool)) (field : String) (rhs : RawExpr) :
    (rawDecisionGuards decisions, [(field, rhs)]) ∈
      rawActionPathAssignmentsFuel (decisions.length + 1)
        (nestRawIteDecisions decisions (rawAssign field rhs)) := by
  induction decisions with
  | nil =>
      change ([], [(field, rhs)]) ∈ [([], [(field, rhs)])]
      simp
  | cons decision tail ih =>
      rcases decision with ⟨condition, takeTrue⟩
      change (rawDecisionGuards ((condition, takeTrue) :: tail), [(field, rhs)]) ∈
        rawActionPathAssignmentsFuel (tail.length + 2)
          (nestRawIteDecisions ((condition, takeTrue) :: tail) (rawAssign field rhs))
      change (rawDecisionGuard (condition, takeTrue) :: rawDecisionGuards tail,
          [(field, rhs)]) ∈ _
      simp only [nestRawIteDecisions,
        rawDecisionGuard, rawApp, RawExprList.ofList, rawActionPathAssignmentsFuel]
      cases takeTrue with
      | true =>
          apply List.mem_append_left
          apply List.mem_map.mpr
          refine ⟨(rawDecisionGuards tail, [(field, rhs)]), ih, ?_⟩
          simp
      | false =>
          apply List.mem_append_right
          apply List.mem_map.mpr
          refine ⟨(rawDecisionGuards tail, [(field, rhs)]), ih, ?_⟩
          simp

/-- The finite interpreter follows every recorded branch choice in a mixed
    conditional chain, then evaluates the leaf assignment in the common
    pre-state. Conditions must be defined Boolean values at the fuel used by
    that traversal. -/
theorem evalRawActionCore_nestRawIteDecisions_assign
    (decisions : List (RawExpr × Bool)) (rhsFuel : Nat)
    (environment : RuntimeEnvironment) (field : String) (rhs : RawExpr)
    (value : RuntimeValue)
    (hConditions : ∀ decision, decision ∈ decisions → ∀ fuel, rhsFuel ≤ fuel →
      evalRawTerm fuel environment decision.1 = some (.bool decision.2))
    (hValue : evalRawTerm rhsFuel environment rhs = some value) :
    evalRawActionCore (rhsFuel + decisions.length + 1) environment
      (nestRawIteDecisions decisions (rawAssign field rhs)) = some [(field, value)] := by
  induction decisions with
  | nil =>
      simp [nestRawIteDecisions, evalRawActionCore, rawAssign, rawApp, hValue]
  | cons decision tail ih =>
      rcases decision with ⟨condition, takeTrue⟩
      have hCondition :
          evalRawTerm (rhsFuel + tail.length + 1) environment condition =
            some (.bool takeTrue) := by
        exact hConditions (condition, takeTrue) (by simp)
          (rhsFuel + tail.length + 1) (by omega)
      cases takeTrue with
      | true =>
          have hRest : ∀ nextDecision, nextDecision ∈ tail → ∀ fuel,
              rhsFuel ≤ fuel →
                evalRawTerm fuel environment nextDecision.1 =
                  some (.bool nextDecision.2) := by
            intro nextDecision hMember fuel hFuel
            exact hConditions nextDecision (by simp [hMember]) fuel hFuel
          have hInner := ih hRest
          have hOuterFuel : rhsFuel + ((condition, true) :: tail).length + 1 =
              rhsFuel + tail.length + 2 := by simp; omega
          rw [hOuterFuel]
          change evalRawActionCore (rhsFuel + tail.length + 2) environment
            (rawApp "ite" [condition,
              nestRawIteDecisions tail (rawAssign field rhs), rawAssign field rhs]) = _
          rw [evalRawActionCore_ite_true (rhsFuel + tail.length + 1) environment
            condition (nestRawIteDecisions tail (rawAssign field rhs))
            (rawAssign field rhs) hCondition]
          simpa [Nat.add_assoc] using hInner
      | false =>
          have hRest : ∀ nextDecision, nextDecision ∈ tail → ∀ fuel,
              rhsFuel ≤ fuel →
                evalRawTerm fuel environment nextDecision.1 =
                  some (.bool nextDecision.2) := by
            intro nextDecision hMember fuel hFuel
            exact hConditions nextDecision (by simp [hMember]) fuel hFuel
          have hInner := ih hRest
          have hOuterFuel : rhsFuel + ((condition, false) :: tail).length + 1 =
              rhsFuel + tail.length + 2 := by simp; omega
          rw [hOuterFuel]
          change evalRawActionCore (rhsFuel + tail.length + 2) environment
            (rawApp "ite" [condition, rawAssign field rhs,
              nestRawIteDecisions tail (rawAssign field rhs)]) = _
          rw [evalRawActionCore_ite_false (rhsFuel + tail.length + 1) environment
            condition (rawAssign field rhs)
            (nestRawIteDecisions tail (rawAssign field rhs)) hCondition]
          simpa [Nat.add_assoc] using hInner

/-- Coupled path extraction and execution theorem for arbitrary finite
    conditional spines, including mixed branch polarity. -/
theorem mixed_conditional_path_runtime_correspondence
    (decisions : List (RawExpr × Bool)) (rhsFuel : Nat)
    (environment : RuntimeEnvironment) (field : String) (rhs : RawExpr)
    (value : RuntimeValue)
    (hConditions : ∀ decision, decision ∈ decisions → ∀ fuel, rhsFuel ≤ fuel →
      evalRawTerm fuel environment decision.1 = some (.bool decision.2))
    (hValue : evalRawTerm rhsFuel environment rhs = some value) :
    (rawDecisionGuards decisions, [(field, rhs)]) ∈
        rawActionPathAssignmentsFuel (decisions.length + 1)
          (nestRawIteDecisions decisions (rawAssign field rhs)) ∧
      evalRawActionCore (rhsFuel + decisions.length + 1) environment
        (nestRawIteDecisions decisions (rawAssign field rhs)) = some [(field, value)] := by
  exact ⟨rawActionPathAssignmentsFuel_nestRawIteDecisions_member decisions field rhs,
    evalRawActionCore_nestRawIteDecisions_assign decisions rhsFuel environment field rhs
      value hConditions hValue⟩

/-- A successful assignment evaluates its right-hand side in the pre-state
    and emits exactly that one field/value update. This is the local value
    semantics needed when composing assignment lists into `actionAll`. -/
theorem evalRawActionCore_assign_success (fuel : Nat)
    (environment : RuntimeEnvironment) (field : String) (rhs : RawExpr)
    (updates : RuntimeUpdates)
    (hRun : evalRawActionCore (fuel + 1) environment (rawAssign field rhs) =
      some updates) :
    ∃ value, evalRawTerm fuel environment rhs = some value ∧
      updates = [(field, value)] := by
  cases hRhs : evalRawTerm fuel environment rhs with
  | none => simp [evalRawActionCore, rawAssign, rawApp, RawExprList.ofList,
      RawExprList.toList, hRhs] at hRun
  | some value =>
      have hUpdates : [(field, value)] = updates := by
        simpa [evalRawActionCore, rawAssign, rawApp, RawExprList.ofList,
          RawExprList.toList, hRhs] using hRun
      exact ⟨value, rfl, hUpdates.symm⟩

/-- The AST projection rewrites `length(history)` to its integer counter. Under
    the concrete representation relation (history is a scalar sequence and
    the counter stores that sequence's length), these source and projected
    terms have the same finite denotation. -/
theorem evalRawTerm_history_length_matches_counter
    (environment : RuntimeEnvironment) (field counter : String)
    (values : List RuntimeValue)
    (hHistory : runtimeLookup environment field = some (.sequence values))
    (hCounter : runtimeLookup environment counter = some (.nat values.length))
    (hValues : runtimeScalarValues values = true) :
    evalRawTerm 2 environment (.app "length"
      (.cons (.name field) .nil)) =
      evalRawTerm 2 environment (.name counter) := by
  simp [evalRawTerm, hHistory, hCounter, evalRawOperation, hValues,
    RawExprList.toList]

theorem projectProofExprFuel_history_length
    (field counter : String)
    (hCounter : historyCounterField field = some counter) :
    projectProofExprFuel 1 (.app "length" (.cons (.name field) .nil)) =
      some (.name counter) := by
  simp [projectProofExprFuel, hCounter]

theorem evalRawTerm_projected_history_length
    (environment : RuntimeEnvironment) (field counter : String)
    (values : List RuntimeValue)
    (hCounterName : historyCounterField field = some counter)
    (hHistory : runtimeLookup environment field = some (.sequence values))
    (hCounter : runtimeLookup environment counter = some (.nat values.length))
    (hValues : runtimeScalarValues values = true) :
    evalRawTerm 2 environment (.app "length"
      (.cons (.name field) .nil)) =
      evalRawTerm 2 environment ((projectProofExprFuel 1
        (.app "length" (.cons (.name field) .nil))).getD (.boolean false)) := by
  rw [projectProofExprFuel_history_length field counter hCounterName]
  exact evalRawTerm_history_length_matches_counter environment field counter values
    hHistory hCounter hValues

theorem projectProofExprFuel_history_append_assignment
    (field counter : String) (item : RawExpr)
    (hCounter : historyCounterField field = some counter) :
    projectProofExprFuel 1
        (rawAssign field (rawApp "append" [rawN field, item])) =
      some (rawAssign counter (rawAdd (rawN counter) (rawInt 1))) := by
  have hField : field ≠ "effectTrace" := by
    intro hEffect
    subst field
    simp [historyCounterField, historyStateField] at hCounter
  change projectProofExprFuel 1 (.app "assign"
    (.cons (.name field) (.cons
      (.app "append" (.cons (.name field) (.cons item .nil))) .nil))) =
    some (.app "assign" (.cons (.name counter) (.cons
      (.app "iadd" (.cons (.name counter) (.cons (.integer 1) .nil))) .nil)))
  simp [projectProofExprFuel, hCounter, hField]

theorem evalRawTerm_iadd (environment : RuntimeEnvironment)
    (left right : RawExpr) (leftValue rightValue : Nat)
    (hLeft : evalRawTerm 1 environment left = some (.nat leftValue))
    (hRight : evalRawTerm 1 environment right = some (.nat rightValue)) :
    evalRawTerm 2 environment (.app "iadd"
      (.cons left (.cons right .nil))) = some (.nat (leftValue + rightValue)) := by
  simp [evalRawTerm, evalRawOperation, RawExprList.toList, hLeft, hRight]

/-- One history append and its projected integer increment produce related
    values under the sequence-length representation relation. -/
theorem evalRawTerm_history_append_matches_counter_increment
    (environment : RuntimeEnvironment) (field counter : String)
    (values : List RuntimeValue) (item : RawExpr) (itemValue : RuntimeValue)
    (hHistory : runtimeLookup environment field = some (.sequence values))
    (hCounter : runtimeLookup environment counter = some (.nat values.length))
    (hValues : runtimeScalarValues values = true)
    (hItem : evalRawTerm 1 environment item = some itemValue)
    (hItemScalar : runtimeScalarValue itemValue = true) :
    evalRawTerm 2 environment (rawApp "append" [rawN field, item]) =
        some (.sequence (values ++ [itemValue])) ∧
      evalRawTerm 2 environment (rawAdd (rawN counter) (rawInt 1)) =
        some (.nat (values.length + 1)) := by
  constructor
  · simp [evalRawTerm, rawApp, rawN, evalRawOperation, hHistory, hItem,
      hValues, hItemScalar, RawExprList.ofList, RawExprList.toList]
  · apply evalRawTerm_iadd
    · simpa [evalRawTerm, rawN] using hCounter
    · simp [evalRawTerm, rawInt]

def runtimeUpdatesMatchAssignments (expression : RawExpr) (updates : RuntimeUpdates) : Bool :=
  updates.all fun update => (rawAssignmentTargets expression).contains update.1

def evalRawAction (fuel : Nat) (environment : RuntimeEnvironment) (expression : RawExpr) :
    Option RuntimeUpdates := do
  let updates ← evalRawActionCore fuel environment expression
  if runtimeUpdatesUnique updates && runtimeUpdatesMatchAssignments expression updates then
    some updates else none

/-- The outer action validator does not change the single assignment's
    evaluated value; its uniqueness and write-frame checks only validate the
    update produced by the core evaluator. -/
theorem evalRawAction_assign_success (fuel : Nat)
    (environment : RuntimeEnvironment) (field : String) (rhs : RawExpr)
    (updates : RuntimeUpdates)
    (hRun : evalRawAction (fuel + 1) environment (rawAssign field rhs) =
      some updates) :
    ∃ value, evalRawTerm fuel environment rhs = some value ∧
      updates = [(field, value)] := by
  unfold evalRawAction at hRun
  cases hCore : evalRawActionCore (fuel + 1) environment (rawAssign field rhs) with
  | none => simp [hCore] at hRun
  | some coreUpdates =>
      simp [hCore] at hRun
      rcases hRun with ⟨_hChecks, rfl⟩
      exact evalRawActionCore_assign_success fuel environment field rhs coreUpdates hCore

/-- Every action batch accepted at the runtime boundary has distinct write
    targets. `actionAll` already checks this while merging its components; the
    outer check makes the property unconditional for every accepted action AST. -/
theorem evalRawAction_success_unique (fuel : Nat) (environment : RuntimeEnvironment)
    (expression : RawExpr) (updates : RuntimeUpdates)
    (hEval : evalRawAction fuel environment expression = some updates) :
    runtimeUpdatesUnique updates = true := by
  unfold evalRawAction at hEval
  cases hCore : evalRawActionCore fuel environment expression with
  | none => simp [hCore] at hEval
  | some coreUpdates =>
      simp [hCore] at hEval
      rcases hEval with ⟨⟨hUnique, _hMatches⟩, hUpdates⟩
      cases hUpdates
      exact hUnique

theorem evalRawActionCore_actionAll_success_unique (fuel : Nat)
    (environment : RuntimeEnvironment) (arguments : RawExprList) (updates : RuntimeUpdates)
    (hEval : evalRawActionCore (fuel + 1) environment (.app "actionAll" arguments) = some updates) :
    runtimeUpdatesUnique updates = true := by
  unfold evalRawActionCore at hEval
  cases hParts : arguments.toList.mapM (evalRawActionCore fuel environment) with
  | none => simp [hParts] at hEval
  | some parts =>
      simp [hParts] at hEval
      exact mergeRuntimeUpdates_success_unique parts updates hEval

theorem evalRawAction_actionAll_success_unique (fuel : Nat)
    (environment : RuntimeEnvironment) (assignments : List (String × RawExpr))
    (updates : RuntimeUpdates)
    (hEval : evalRawAction (fuel + 1) environment
      (rawApp "actionAll" (assignments.map fun pair => rawAssign pair.1 pair.2)) =
        some updates) :
    runtimeUpdatesUnique updates = true := by
  unfold evalRawAction at hEval
  cases hCore : evalRawActionCore (fuel + 1) environment
      (rawApp "actionAll" (assignments.map fun pair => rawAssign pair.1 pair.2)) with
  | none => simp [hCore] at hEval
  | some coreUpdates =>
      simp [hCore] at hEval
      rcases hEval with ⟨⟨hUnique, _hMatches⟩, rfl⟩
      exact hUnique

theorem evalRawAction_targets_are_assignments (fuel : Nat)
    (environment : RuntimeEnvironment) (expression : RawExpr) (updates : RuntimeUpdates)
    (hEval : evalRawAction fuel environment expression = some updates) :
    ∀ update ∈ updates, ∃ value, (update.1, value) ∈ rawAssignments expression := by
  unfold evalRawAction at hEval
  cases hCore : evalRawActionCore fuel environment expression with
  | none => simp [hCore] at hEval
  | some coreUpdates =>
      simp [hCore] at hEval
      rcases hEval with ⟨⟨_hUnique, hAll⟩, rfl⟩
      intro update hUpdate
      have hContains := List.all_eq_true.mp hAll update hUpdate
      have hTarget := List.contains_iff_mem.mp hContains
      change update.1 ∈ (rawAssignments expression).map Prod.fst at hTarget
      obtain ⟨assignment, hAssignment, hField⟩ := List.mem_map.mp hTarget
      rcases assignment with ⟨field, value⟩
      change field = update.1 at hField
      subst field
      exact ⟨value, hAssignment⟩

def applyRuntimeUpdates (environment : RuntimeEnvironment) (updates : RuntimeUpdates) :
    RuntimeEnvironment :=
  updates.foldl (fun current (field, value) => runtimeSet current field value) environment

/-- Relational state invariant for one full history list and its projected
    integer length field. -/
def runtimeHistoryCounterRelatedAt (full projected : RuntimeEnvironment)
    (field counter : String) : Prop :=
  ∃ values, runtimeLookup full field = some (.sequence values) ∧
    runtimeLookup projected counter = some (.nat values.length)

/-- The history/count abstraction intentionally forgets history contents. Two
    distinct one-element histories can be related to the same projected count;
    consequently this relation only supports properties that factor through
    history length, not properties that inspect the concrete events. -/
theorem runtimeHistoryCounterRelatedAt_forgets_history_contents :
    runtimeHistoryCounterRelatedAt
        [("trace", .sequence [.nat 1])] [("traceCount", .nat 1)]
        "trace" "traceCount" ∧
    runtimeHistoryCounterRelatedAt
        [("trace", .sequence [.nat 2])] [("traceCount", .nat 1)]
        "trace" "traceCount" ∧
    runtimeLookup [("trace", .sequence [.nat 1])] "trace" ≠
      runtimeLookup [("trace", .sequence [.nat 2])] "trace" := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨[.nat 1], by simp [runtimeLookup], by simp [runtimeLookup]⟩
  · exact ⟨[.nat 2], by simp [runtimeLookup], by simp [runtimeLookup]⟩
  · simp [runtimeLookup]

/-- Related history/count states agree on the admitted `length(history)`
    observation. Callers need only establish that the concrete history contains
    scalar values, matching the finite runtime's supported sequence domain. -/
theorem runtimeHistoryCounterRelatedAt_length_observation
    (full projected : RuntimeEnvironment) (field counter : String)
    (hRelated : runtimeHistoryCounterRelatedAt full projected field counter)
    (hScalars : ∀ values, runtimeLookup full field = some (.sequence values) →
      runtimeScalarValues values = true) :
    evalRawTerm 2 full (.app "length" (.cons (.name field) .nil)) =
      evalRawTerm 2 projected (.name counter) := by
  obtain ⟨values, hHistory, hCounter⟩ := hRelated
  simp [evalRawTerm, evalRawOperation, RawExprList.toList,
    hHistory, hCounter, hScalars values hHistory]

theorem runtimeHistoryCounterRelatedAt_append_update
    (full projected : RuntimeEnvironment) (field counter : String)
    (values : List RuntimeValue) (item : RuntimeValue)
    (hRelated : runtimeHistoryCounterRelatedAt full projected field counter)
    (hCurrent : runtimeLookup full field = some (.sequence values)) :
    runtimeHistoryCounterRelatedAt
      (runtimeSet full field (.sequence (values ++ [item])))
      (runtimeSet projected counter (.nat (values.length + 1))) field counter := by
  obtain ⟨oldValues, hFull, hProjected⟩ := hRelated
  have hValues : oldValues = values := by
    have hEq := hFull.symm.trans hCurrent
    simpa using hEq
  subst oldValues
  refine ⟨values ++ [item], ?_, ?_⟩
  · exact runtimeLookup_runtimeSet_of_present full field (.sequence values)
      (.sequence (values ++ [item])) hCurrent
  · have hCounter : runtimeLookup projected counter = some (.nat values.length) := hProjected
    have hUpdated := runtimeLookup_runtimeSet_of_present projected counter
      (.nat values.length) (.nat (values.length + 1)) hCounter
    simpa using hUpdated

def runtimeHistoryCounterPairsRelated (pairs : List (String × String))
    (full projected : RuntimeEnvironment) : Prop :=
  ∀ pair, pair ∈ pairs →
    runtimeHistoryCounterRelatedAt full projected pair.1 pair.2

structure RuntimeHistoryAppend where
  field : String
  counter : String
  values : List RuntimeValue
  itemExpr : RawExpr
  item : RuntimeValue
  deriving Repr

def historyAppendFullUpdate (append : RuntimeHistoryAppend) : String × RuntimeValue :=
  (append.field, .sequence (append.values ++ [append.item]))

theorem historyAppendFullUpdates_unique_fields (appends : List RuntimeHistoryAppend)
    (hUnique : runtimeUpdatesUnique (appends.map historyAppendFullUpdate) = true) :
    List.Pairwise (fun (left : RuntimeHistoryAppend) => fun (right : RuntimeHistoryAppend) =>
      left.field ≠ right.field) appends := by
  induction appends with
  | nil => simp
  | cons head tail ih =>
      have hUniquePairwise := runtimeUpdatesUnique_pairwise_fields
        (List.map historyAppendFullUpdate (head :: tail)) hUnique
      simp only [List.map_cons, runtimeUpdatesUnique, Bool.and_eq_true] at hUnique
      cases hUniquePairwise with
      | cons hHeadTail hTail =>
          apply List.Pairwise.cons
          · intro append hAppend
            have hMapped : historyAppendFullUpdate append ∈
                tail.map historyAppendFullUpdate :=
              List.mem_map.mpr ⟨append, hAppend, rfl⟩
            have hTargetNe := hHeadTail (historyAppendFullUpdate append) hMapped
            intro hSame
            apply hTargetNe
            simpa [historyAppendFullUpdate] using hSame
          · exact ih hUnique.2

def historyAppendCounterUpdate (append : RuntimeHistoryAppend) : String × RuntimeValue :=
  (append.counter, .nat (append.values.length + 1))

def historyAppendSourceAssignment (append : RuntimeHistoryAppend) : String × RawExpr :=
  (append.field, rawApp "append" [rawN append.field, append.itemExpr])

def historyAppendProofAssignment (append : RuntimeHistoryAppend) : String × RawExpr :=
  (append.counter, rawAdd (rawN append.counter) (rawInt 1))

theorem historyCounterPairs_mem_spec (pair : String × String)
    (hPair : pair ∈ historyCounterPairs) :
    historyStateField pair.1 = true ∧ pair.2 = pair.1 ++ "Count" := by
  rcases List.mem_map.mp hPair with ⟨field, hField, hEq⟩
  cases hEq
  constructor
  · simpa [historyStateField, historyStateFields] using hField
  · rfl

theorem string_append_fixed_suffix_injective (left right suffix : String)
    (hEqual : left ++ suffix = right ++ suffix) : left = right := by
  apply String.toList_inj.mp
  have hLists := congrArg String.toList hEqual
  rw [String.toList_append, String.toList_append] at hLists
  exact List.append_cancel_right hLists

theorem historyCounterPairs_unique_at (field counter : String)
    (hSelected : (field, counter) ∈ historyCounterPairs) :
    ∀ pair, pair ∈ historyCounterPairs → (pair.1 = field ↔ pair.2 = counter) := by
  obtain ⟨_, hCounter⟩ := historyCounterPairs_mem_spec (field, counter) hSelected
  intro pair hPair
  obtain ⟨_, hPairCounter⟩ := historyCounterPairs_mem_spec pair hPair
  constructor
  · intro hField
    rw [hField] at hPairCounter
    exact hPairCounter.trans hCounter.symm
  · intro hCounterEq
    apply string_append_fixed_suffix_injective pair.1 field "Count"
    calc
      pair.1 ++ "Count" = pair.2 := hPairCounter.symm
      _ = counter := hCounterEq
      _ = field ++ "Count" := hCounter

theorem historyAppendFullUpdates_pairwise (appends : List RuntimeHistoryAppend)
    (hDistinct : List.Pairwise (fun left right => left.field ≠ right.field) appends) :
    List.Pairwise (fun left right : String × RuntimeValue => left.1 ≠ right.1)
      (appends.map historyAppendFullUpdate) := by
  induction appends with
  | nil => simp
  | cons head tail ih =>
      cases hDistinct with
      | cons hHeadTail hTail =>
          apply List.Pairwise.cons
          · intro update hUpdate
            rcases List.mem_map.mp hUpdate with ⟨append, hAppend, hEq⟩
            have hFields := hHeadTail append hAppend
            intro hTargetEq
            apply hFields
            calc
              head.field = update.1 := hTargetEq
              _ = append.field := by
                simpa [historyAppendFullUpdate] using
                  (congrArg Prod.fst hEq).symm
          · exact ih hTail

theorem historyAppendCounterUpdates_pairwise (full : RuntimeEnvironment)
    (appends : List RuntimeHistoryAppend)
    (hValid : ∀ append, append ∈ appends →
      (append.field, append.counter) ∈ historyCounterPairs ∧
      runtimeLookup full append.field = some (.sequence append.values))
    (hDistinct : List.Pairwise (fun left right => left.field ≠ right.field) appends) :
    List.Pairwise (fun left right : String × RuntimeValue => left.1 ≠ right.1)
      (appends.map historyAppendCounterUpdate) := by
  induction appends with
  | nil => simp
  | cons head tail ih =>
      cases hDistinct with
      | cons hHeadTail hTail =>
          apply List.Pairwise.cons
          · intro update hUpdate
            rcases List.mem_map.mp hUpdate with ⟨append, hAppend, hEq⟩
            have hHeadSelected := (hValid head (by simp)).1
            have hAppendSelected := (hValid append (List.mem_cons_of_mem head hAppend)).1
            intro hTargetEq
            have hCounterEq : append.counter = head.counter := by
              calc
                append.counter = update.1 := congrArg Prod.fst hEq
                _ = head.counter := hTargetEq.symm
            have hFieldsEq := (historyCounterPairs_unique_at head.field head.counter
              hHeadSelected (append.field, append.counter) hAppendSelected).mpr hCounterEq
            apply hHeadTail append hAppend
            exact hFieldsEq.symm
          · apply ih
            · intro append hAppend
              exact hValid append (List.mem_cons_of_mem head hAppend)
            · exact hTail

/-- The concrete state update induced by appending a scalar history event and
    its proof-projection counter increment preserves the history/count state
    relation, regardless of the unrelated initial environment entries. -/
theorem applyRuntimeUpdates_append_preserves_history_counter_relation
    (field counter : String) (values : List RuntimeValue) (item : RuntimeValue) :
    runtimeHistoryCounterRelatedAt
      (applyRuntimeUpdates [(field, .sequence values)]
        [(field, .sequence (values ++ [item]))])
      (applyRuntimeUpdates [(counter, .nat values.length)]
        [(counter, .nat (values.length + 1))])
      field counter := by
  refine ⟨values ++ [item], ?_, ?_⟩
  · simp [applyRuntimeUpdates, runtimeSet, runtimeLookup]
  · simp [applyRuntimeUpdates, runtimeSet, runtimeLookup]

/-- One-step semantic simulation for the concrete single-field abstraction:
    the full model appends a scalar history value, the projection increments
    its counter, and the post-states satisfy the length/count relation. -/
theorem finite_history_counter_projection_step
    (field counter : String) (values : List RuntimeValue)
    (item : RawExpr) (itemValue : RuntimeValue)
    (hCounterName : historyCounterField field = some counter)
    (hValues : runtimeScalarValues values = true)
    (hItemEval : evalRawTerm 1 [(field, .sequence values)] item = some itemValue)
    (hItemScalar : runtimeScalarValue itemValue = true) :
    projectProofExprFuel 1
        (rawAssign field (rawApp "append" [rawN field, item])) =
      some (rawAssign counter (rawAdd (rawN counter) (rawInt 1))) ∧
    evalRawTerm 2 [(field, .sequence values)]
        (rawApp "append" [rawN field, item]) =
      some (.sequence (values ++ [itemValue])) ∧
    evalRawTerm 2 [(counter, .nat values.length)]
        (rawAdd (rawN counter) (rawInt 1)) =
      some (.nat (values.length + 1)) ∧
    runtimeHistoryCounterRelatedAt
      (applyRuntimeUpdates [(field, .sequence values)]
        [(field, .sequence (values ++ [itemValue]))])
      (applyRuntimeUpdates [(counter, .nat values.length)]
        [(counter, .nat (values.length + 1))]) field counter := by
  have hHistory : runtimeLookup [(field, .sequence values)] field =
      some (.sequence values) := by simp [runtimeLookup]
  have hFull : evalRawTerm 2 [(field, .sequence values)]
      (rawApp "append" [rawN field, item]) =
        some (.sequence (values ++ [itemValue])) := by
    simp [evalRawTerm, rawApp, rawN, evalRawOperation, hItemEval,
      hHistory, hValues, hItemScalar, RawExprList.ofList, RawExprList.toList]
  have hProjected : evalRawTerm 2 [(counter, .nat values.length)]
      (rawAdd (rawN counter) (rawInt 1)) = some (.nat (values.length + 1)) := by
    apply evalRawTerm_iadd
    · simp [evalRawTerm, rawN, runtimeLookup]
    · simp [evalRawTerm, rawInt]
  exact ⟨projectProofExprFuel_history_append_assignment field counter item hCounterName,
    hFull, hProjected,
    applyRuntimeUpdates_append_preserves_history_counter_relation
      field counter values itemValue⟩
theorem runtimeSet_preserves_other_field (environment : RuntimeEnvironment)
    (field query : String) (value : RuntimeValue) (hDifferent : query ≠ field) :
    runtimeLookup (runtimeSet environment field value) query = runtimeLookup environment query := by
  induction environment with
  | nil => simp [runtimeSet, runtimeLookup, beq_iff_eq, Ne.symm hDifferent]
  | cons entry rest ih =>
      rcases entry with ⟨name, current⟩
      by_cases hQuery : name = query
      · subst name
        simp [runtimeSet, runtimeLookup, beq_iff_eq, hDifferent]
      · by_cases hNameField : (name == field) = true
        · have hNameNotQuery : (name == query) = false := by
            simp [hQuery]
          simp [runtimeSet, runtimeLookup, hNameField, hNameNotQuery]
        · have hNameNotQuery : (name == query) = false := by
            simp [hQuery]
          simp only [runtimeSet, hNameField]
          simpa [runtimeLookup, hNameNotQuery] using ih

theorem runtimeHistoryCounterRelatedAt_preserves_other_update
    (full projected : RuntimeEnvironment) (field counter otherField otherCounter : String)
    (fullValue projectedValue : RuntimeValue)
    (hRelated : runtimeHistoryCounterRelatedAt full projected otherField otherCounter)
    (hFieldDifferent : otherField ≠ field)
    (hCounterDifferent : otherCounter ≠ counter) :
    runtimeHistoryCounterRelatedAt
      (runtimeSet full field fullValue)
      (runtimeSet projected counter projectedValue) otherField otherCounter := by
  obtain ⟨values, hFull, hProjected⟩ := hRelated
  refine ⟨values, ?_, ?_⟩
  · rw [runtimeSet_preserves_other_field full field otherField fullValue hFieldDifferent]
    exact hFull
  · rw [runtimeSet_preserves_other_field projected counter otherCounter projectedValue hCounterDifferent]
    exact hProjected

theorem runtimeHistoryCounterPairsRelated_append_update
    (pairs : List (String × String)) (full projected : RuntimeEnvironment)
    (field counter : String) (values : List RuntimeValue) (item : RuntimeValue)
    (hRelated : runtimeHistoryCounterPairsRelated pairs full projected)
    (hSelected : (field, counter) ∈ pairs)
    (hUnique : ∀ pair, pair ∈ pairs → (pair.1 = field ↔ pair.2 = counter))
    (hCurrent : runtimeLookup full field = some (.sequence values)) :
    runtimeHistoryCounterPairsRelated pairs
      (runtimeSet full field (.sequence (values ++ [item])))
      (runtimeSet projected counter (.nat (values.length + 1))) := by
  intro pair hPair
  rcases pair with ⟨source, target⟩
  have hPairRelated := hRelated (source, target) hPair
  by_cases hField : source = field
  · have hCounter : target = counter := (hUnique (source, target) hPair).mp hField
    subst source
    subst target
    exact runtimeHistoryCounterRelatedAt_append_update full projected field counter
      values item (hRelated (field, counter) hSelected) hCurrent
  · have hCounter : target ≠ counter := by
      intro hEq
      exact hField ((hUnique (source, target) hPair).mpr hEq)
    exact runtimeHistoryCounterRelatedAt_preserves_other_update full projected
      field counter source target (.sequence (values ++ [item]))
      (.nat (values.length + 1)) hPairRelated hField hCounter

theorem historyCounterPairs_append_update
    (full projected : RuntimeEnvironment) (field counter : String)
    (values : List RuntimeValue) (item : RuntimeValue)
    (hRelated : runtimeHistoryCounterPairsRelated historyCounterPairs full projected)
    (hSelected : (field, counter) ∈ historyCounterPairs)
    (hCurrent : runtimeLookup full field = some (.sequence values)) :
    runtimeHistoryCounterPairsRelated historyCounterPairs
      (runtimeSet full field (.sequence (values ++ [item])))
      (runtimeSet projected counter (.nat (values.length + 1))) := by
  exact runtimeHistoryCounterPairsRelated_append_update historyCounterPairs full projected
    field counter values item hRelated hSelected
    (historyCounterPairs_unique_at field counter hSelected) hCurrent

theorem applyRuntimeHistoryAppendBatch_preserves_relation
    (full projected : RuntimeEnvironment) (appends : List RuntimeHistoryAppend)
    (hRelated : runtimeHistoryCounterPairsRelated historyCounterPairs full projected)
    (hValid : ∀ append, append ∈ appends →
      (append.field, append.counter) ∈ historyCounterPairs ∧
      runtimeLookup full append.field = some (.sequence append.values))
    (hDistinct : List.Pairwise (fun left right => left.field ≠ right.field) appends) :
    runtimeHistoryCounterPairsRelated historyCounterPairs
      (applyRuntimeUpdates full (appends.map historyAppendFullUpdate))
      (applyRuntimeUpdates projected (appends.map historyAppendCounterUpdate)) := by
  revert hValid hDistinct
  induction appends generalizing full projected with
  | nil =>
      intro _ _
      simpa [applyRuntimeUpdates] using hRelated
  | cons head tail ih =>
      intro hValid hDistinct
      cases hDistinct with
      | cons hHeadTail hTailDistinct =>
          obtain ⟨hSelected, hCurrent⟩ := hValid head (by simp)
          have hAfterHead := historyCounterPairs_append_update full projected
            head.field head.counter head.values head.item hRelated hSelected hCurrent
          have hTailValid : ∀ append, append ∈ tail →
              (append.field, append.counter) ∈ historyCounterPairs ∧
              runtimeLookup
                (runtimeSet full head.field
                  (.sequence (head.values ++ [head.item]))) append.field =
                  some (.sequence append.values) := by
            intro append hAppend
            obtain ⟨hSelectedTail, hCurrentTail⟩ :=
              hValid append (List.mem_cons_of_mem head hAppend)
            refine ⟨hSelectedTail, ?_⟩
            rw [runtimeSet_preserves_other_field full head.field append.field
              (.sequence (head.values ++ [head.item]))
              (Ne.symm (hHeadTail append hAppend))]
            exact hCurrentTail
          have hAfterTail := ih
            (runtimeSet full head.field (.sequence (head.values ++ [head.item])))
            (runtimeSet projected head.counter (.nat (head.values.length + 1)))
            hAfterHead hTailValid hTailDistinct
          simpa [applyRuntimeUpdates, historyAppendFullUpdate,
            historyAppendCounterUpdate] using hAfterTail

theorem runtimeLookup_applyUpdates_of_unmodified (environment : RuntimeEnvironment)
    (updates : RuntimeUpdates) (query : String)
    (hUnmodified : ∀ update ∈ updates, update.1 ≠ query) :
    runtimeLookup (applyRuntimeUpdates environment updates) query =
      runtimeLookup environment query := by
  induction updates generalizing environment with
  | nil => rfl
  | cons update rest ih =>
      change runtimeLookup (applyRuntimeUpdates
        (runtimeSet environment update.1 update.2) rest) query = runtimeLookup environment query
      rw [ih (runtimeSet environment update.1 update.2)]
      · exact runtimeSet_preserves_other_field environment update.1 query update.2
          (Ne.symm (hUnmodified update (by simp)))
      · intro next hNext
        exact hUnmodified next (List.mem_cons_of_mem update hNext)

theorem runtimeLookup_runtimeSet (environment : RuntimeEnvironment) (field : String)
    (value : RuntimeValue) :
    runtimeLookup (runtimeSet environment field value) field = some value := by
  induction environment with
  | nil => simp [runtimeLookup, runtimeSet]
  | cons entry rest ih =>
      rcases entry with ⟨name, current⟩
      by_cases hName : name == field
      · simp [runtimeLookup, runtimeSet, hName]
      · simpa [runtimeLookup, runtimeSet, hName] using ih

/-- A successful update batch with unique targets leaves every written field
    holding the value supplied by that batch. This captures the post-state
    meaning of simultaneous Quint `actionAll` assignments even though the
    executable interpreter applies the validated list as a fold. -/
theorem runtimeLookup_applyUpdates_of_member_unique (environment : RuntimeEnvironment)
    (updates : RuntimeUpdates) (field : String) (value : RuntimeValue)
    (hUnique : runtimeUpdatesUnique updates = true)
    (hMember : (field, value) ∈ updates) :
    runtimeLookup (applyRuntimeUpdates environment updates) field = some value := by
  induction updates generalizing environment with
  | nil => simp at hMember
  | cons head tail ih =>
      have hUniqueParts :
          !(tail.any fun update => update.1 == head.1) = true ∧
            runtimeUpdatesUnique tail = true := by
        simpa [runtimeUpdatesUnique] using hUnique
      have hPairwise := runtimeUpdatesUnique_pairwise_fields (head :: tail) hUnique
      cases hPairwise with
      | cons hHeadTail hTailPairwise =>
          rcases List.mem_cons.mp hMember with hHead | hTail
          · have hEq : field = head.1 ∧ value = head.2 := by
              exact Prod.mk.inj hHead
            rcases hEq with ⟨hField, hValue⟩
            subst field
            subst value
            rcases head with ⟨headField, headValue⟩
            have hTailUnmodified : ∀ update, update ∈ tail → update.1 ≠ headField := by
              intro update hIn hSame
              exact hHeadTail update hIn hSame.symm
            change runtimeLookup
              (applyRuntimeUpdates (runtimeSet environment headField headValue) tail) headField =
              some headValue
            rw [runtimeLookup_applyUpdates_of_unmodified
              (runtimeSet environment headField headValue) tail headField hTailUnmodified]
            exact runtimeLookup_runtimeSet environment headField headValue
          · have hTailUnique : runtimeUpdatesUnique tail = true :=
              hUniqueParts.2
            rcases head with ⟨headField, headValue⟩
            change runtimeLookup
              (applyRuntimeUpdates (runtimeSet environment headField headValue) tail) field =
              some value
            exact ih (runtimeSet environment headField headValue) hTailUnique hTail


/-- Lift selected-path RHS/update correspondence to the post-state: every
    write on the executed path is readable with the same value after applying
    the successful update batch. Uniqueness is the condition that prevents a
    later assignment from masking that observation. -/
theorem rawFiniteActionTree_success_path_writes_observed
    (tree : RawFiniteActionTree) (fuel : Nat)
    (environment : RuntimeEnvironment) (updates : RuntimeUpdates)
    (hHeight : tree.height + 1 ≤ fuel) (hSafe : tree.syntaxSafe = true)
    (hRun : evalRawActionCore fuel environment tree.toRawExpr = some updates) :
    ∃ path writes,
      (path, writes) ∈ rawActionPathAssignmentsFuel fuel tree.toRawExpr ∧
      RawActionPathGuardsHold environment path ∧
      RawActionWritesEvaluate environment writes updates ∧
      (∀ field rhs, (field, rhs) ∈ writes →
        ∃ value termFuel,
          evalRawTerm termFuel environment rhs = some value ∧
          runtimeLookup (applyRuntimeUpdates environment updates) field = some value) := by
  obtain ⟨path, writes, hPath, hGuards, hValues⟩ :=
    rawFiniteActionTree_success_path_member tree fuel environment updates
      hHeight hSafe hRun
  have hUnique := rawFiniteActionTree_success_updates_unique tree fuel
    environment updates hHeight hSafe hRun
  refine ⟨path, writes, hPath, hGuards, hValues, ?_⟩
  intro field rhs hWrite
  obtain ⟨value, termFuel, hValue, hUpdate⟩ := hValues.1 field rhs hWrite
  have hObserved := runtimeLookup_applyUpdates_of_member_unique
    environment updates field value hUnique hUpdate
  exact ⟨value, termFuel, hValue, hObserved⟩


def runRawAction (fuel : Nat) (environment : RuntimeEnvironment) (expression : RawExpr) :
    Option RuntimeEnvironment := do
  let updates ← evalRawAction fuel environment expression
  pure (applyRuntimeUpdates environment updates)

/-- Once an action evaluator returns a unique update batch, reading a field
    it writes from the resulting raw-action state yields the evaluated value.
    This packages the evaluator result with the post-state fold semantics. -/
theorem runRawAction_lookup_of_evaluated_update (fuel : Nat)
    (environment : RuntimeEnvironment) (expression : RawExpr)
    (updates : RuntimeUpdates) (field : String) (value : RuntimeValue)
    (hEval : evalRawAction fuel environment expression = some updates)
    (hMember : (field, value) ∈ updates) :
    ∃ next, runRawAction fuel environment expression = some next ∧
      runtimeLookup next field = some value := by
  refine ⟨applyRuntimeUpdates environment updates, ?_, ?_⟩
  · simp [runRawAction, hEval]
  · exact runtimeLookup_applyUpdates_of_member_unique environment updates field value
      (evalRawAction_success_unique fuel environment expression updates hEval) hMember


theorem runRawAction_preserves_unmodified_field (fuel : Nat)
    (environment next : RuntimeEnvironment) (expression : RawExpr) (query : String)
    (hRun : runRawAction fuel environment expression = some next)
    (hUnmodified : ∀ updates, evalRawAction fuel environment expression = some updates →
      ∀ update ∈ updates, update.1 ≠ query) :
    runtimeLookup next query = runtimeLookup environment query := by
  unfold runRawAction at hRun
  cases hUpdates : evalRawAction fuel environment expression with
  | none => simp [hUpdates] at hRun
  | some updates =>
      simp [hUpdates] at hRun
      subst next
      exact runtimeLookup_applyUpdates_of_unmodified environment updates query
        (hUnmodified updates hUpdates)

theorem runRawAction_preserves_field_absent_from_assignments (fuel : Nat)
    (environment next : RuntimeEnvironment) (expression : RawExpr) (query : String)
    (hRun : runRawAction fuel environment expression = some next)
    (hAbsent : ∀ field value, (field, value) ∈ rawAssignments expression →
      field ≠ query) :
    runtimeLookup next query = runtimeLookup environment query := by
  apply runRawAction_preserves_unmodified_field fuel environment next expression query hRun
  intro updates hUpdates update hUpdate
  have hTarget := evalRawAction_targets_are_assignments fuel environment expression updates hUpdates
  obtain ⟨value, hTargetUpdate⟩ := hTarget update hUpdate
  exact hAbsent update.1 value hTargetUpdate

def guardRuntimeEnvironment (environment : GuardEnvironment) : RuntimeEnvironment := [
  ("actor", .nat environment.actorId), ("request", .nat environment.requestId),
  ("owner", .nat 1), ("manager", .nat 10), ("peer", .nat 11),
  ("first", .nat 1), ("second", .nat 2),
  ("requestRows", .set (if environment.hasRequestRow then [.nat environment.requestId] else [])),
  ("approved", .set (if environment.alreadyApproved then [.nat environment.requestId] else [])),
  ("used", .nat environment.used), ("requestDays", .nat environment.requestDays),
  ("total", .nat environment.total)
]

def expectedActionGuardsRuntimeConsistent (environment : GuardEnvironment) : Bool :=
  expectedActionGuards.all fun (_, guards) => guards.all fun guard =>
    match evalRawGuard environment guard,
        evalRawTerm 10 (guardRuntimeEnvironment environment) guard with
    | some expected, some (.bool actual) => expected == actual
    | _, _ => false

theorem runtimeScalarMember_singleton_nat (value : Nat) :
    runtimeScalarMember (.nat value) [.nat value] = true := by
  simp [runtimeScalarMember, runtimeScalarEq]

theorem runtimeScalarMember_empty_nat (value : Nat) :
    runtimeScalarMember (.nat value) [] = false := rfl

theorem runtimeScalarSetEq_singleton_nat (value : Nat) :
    runtimeScalarSetEq [.nat value] [.nat value] = true := by
  simp [runtimeScalarSetEq, runtimeScalarSubset, runtimeScalarMember,
    runtimeScalarEq]

theorem expectedActionGuardsRuntimeConsistent_sound (environment : GuardEnvironment) :
    expectedActionGuardsRuntimeConsistent environment = true := by
  cases hRow : environment.hasRequestRow <;>
    cases hApproved : environment.alreadyApproved <;>
    simp [expectedActionGuardsRuntimeConsistent, expectedActionGuards,
    evalRawGuard, evalGuardScalar, evalRawTerm, evalRawOperation,
    guardRuntimeEnvironment, runtimeLookup, runtimeMember, runtimeValueEq,
    runtimeScalarValue, runtimeScalarValues, runtimeScalarEq,
    runtimeEqualitySupported, runtimeScalarSetEq, rawN, rawApp, rawEq,
    rawNeq, rawIn, rawNot, rawAdd, rawWithinBalance, rawOverBalance,
    RawExprList.ofList, RawExprList.toList, hRow, hApproved,
    ]
  all_goals
    change (environment.actorId != 1) = (!(environment.actorId == 1))
    cases hActor : environment.actorId == 1 <;> simp_all

theorem evalRawTerm_integer (fuel : Nat) (environment : RuntimeEnvironment) (value : Nat) :
    evalRawTerm (fuel + 1) environment (.integer value) = some (.nat value) := by
  simp [evalRawTerm]

theorem evalRawAction_assignment (fuel : Nat) (environment : RuntimeEnvironment)
    (field : String) (expression : RawExpr) (value : RuntimeValue)
    (hValue : evalRawTerm fuel environment expression = some value) :
    evalRawAction (fuel + 1) environment (rawAssign field expression) =
      some [(field, value)] := by
  simp [evalRawAction, evalRawActionCore, runtimeUpdatesMatchAssignments,
    runtimeUpdatesUnique,
    rawAssignmentTargets, rawAssignments, rawAssignmentsFuel, rawArgsAssignmentsFuel,
    rawExprDecodeFuelBound, rawAssign, rawApp, RawExprList.ofList,
    RawExprList.toList, hValue]

theorem evalRawAction_actionAll_two_assignments (fuel : Nat)
    (environment : RuntimeEnvironment) (field₁ field₂ : String)
    (expression₁ expression₂ : RawExpr) (value₁ value₂ : RuntimeValue)
    (hValue₁ : evalRawTerm fuel environment expression₁ = some value₁)
    (hValue₂ : evalRawTerm fuel environment expression₂ = some value₂)
    (hDistinct : field₁ ≠ field₂) :
    evalRawAction (fuel + 2) environment
      (rawApp "actionAll" [rawAssign field₁ expression₁,
        rawAssign field₂ expression₂]) =
      some [(field₁, value₁), (field₂, value₂)] := by
  simp [evalRawAction, evalRawActionCore, runtimeUpdatesMatchAssignments,
    rawAssignmentTargets, rawAssignments, rawAssignmentsFuel,
    rawArgsAssignmentsFuel, rawExprDecodeFuelBound, rawApp, rawAssign,
    RawExprList.ofList, RawExprList.toList, mergeRuntimeUpdates,
    runtimeUpdatesUnique, hValue₁, hValue₂, hDistinct.symm]

/-- Invert a successful two-field `actionAll`: its output values are exactly
    the two right-hand sides evaluated against the same pre-state. This is
    the value-level counterpart to `evalRawAction_actionAll_two_assignments`.
    Pairwise-distinct targets are required because duplicate Quint assignments
    are rejected by the finite runtime validator. -/
theorem evalRawAction_actionAll_two_assignments_success (fuel : Nat)
    (environment : RuntimeEnvironment) (field₁ field₂ : String)
    (expression₁ expression₂ : RawExpr) (updates : RuntimeUpdates)
    (hDistinct : field₁ ≠ field₂)
    (hRun : evalRawAction (fuel + 2) environment
      (rawApp "actionAll" [rawAssign field₁ expression₁,
        rawAssign field₂ expression₂]) = some updates) :
    ∃ value₁ value₂,
      evalRawTerm fuel environment expression₁ = some value₁ ∧
      evalRawTerm fuel environment expression₂ = some value₂ ∧
      updates = [(field₁, value₁), (field₂, value₂)] := by
  cases hValue₁ : evalRawTerm fuel environment expression₁ with
  | none => simp [evalRawAction, evalRawActionCore, rawApp, rawAssign,
      RawExprList.ofList, RawExprList.toList, hValue₁] at hRun
  | some value₁ =>
      cases hValue₂ : evalRawTerm fuel environment expression₂ with
      | none => simp [evalRawAction, evalRawActionCore, rawApp, rawAssign,
          RawExprList.ofList, RawExprList.toList, hValue₁, hValue₂] at hRun
      | some value₂ =>
          have hUpdates : [(field₁, value₁), (field₂, value₂)] = updates := by
            simpa [evalRawAction, evalRawActionCore, runtimeUpdatesMatchAssignments,
              rawAssignmentTargets, rawAssignments, rawAssignmentsFuel,
              rawArgsAssignmentsFuel, rawExprDecodeFuelBound, rawApp, rawAssign,
              RawExprList.ofList, RawExprList.toList, mergeRuntimeUpdates,
              runtimeUpdatesUnique, hValue₁, hValue₂, hDistinct.symm] using hRun
          exact ⟨value₁, value₂, rfl, rfl, hUpdates.symm⟩

inductive RuntimeAssignmentsEvaluate (fuel : Nat) (environment : RuntimeEnvironment) :
    List (String × RawExpr) → RuntimeUpdates → Prop where
  | nil : RuntimeAssignmentsEvaluate fuel environment [] []
  | cons {assignment update assignments updates}
      (hField : assignment.1 = update.1)
      (hValue : evalRawTerm fuel environment assignment.2 = some update.2)
      (hTail : RuntimeAssignmentsEvaluate fuel environment assignments updates) :
      RuntimeAssignmentsEvaluate fuel environment (assignment :: assignments)
        (update :: updates)

theorem flatten_map_singletons (updates : RuntimeUpdates) :
    (updates.map fun (field, value) => [(field, value)]).flatten = updates := by
  induction updates with
  | nil => rfl
  | cons update rest ih => simp [ih]

/-- Invert the evaluator's `mapM` over a literal assignment list. Every
    successful component is a singleton update whose value is the RHS
    evaluated in the shared pre-state, and the component results preserve list
    order. -/
theorem evalRawActionCore_assignment_mapM_success
    (fuel : Nat) (environment : RuntimeEnvironment)
    (assignments : List (String × RawExpr)) (parts : List RuntimeUpdates)
    (hMap : List.mapM (evalRawActionCore (fuel + 1) environment)
      (assignments.map fun pair => rawAssign pair.1 pair.2) = some parts) :
    ∃ updates, RuntimeAssignmentsEvaluate fuel environment assignments updates ∧
      parts = updates.map fun (field, value) => [(field, value)] := by
  induction assignments generalizing parts with
  | nil =>
      simp only [List.map_nil, List.mapM_nil] at hMap
      cases hMap
      exact ⟨[], .nil, rfl⟩
  | cons head tail ih =>
      rcases head with ⟨field, rhs⟩
      simp only [List.map_cons, List.mapM_cons] at hMap
      cases hHead : evalRawActionCore (fuel + 1) environment (rawAssign field rhs) with
      | none => simp [hHead] at hMap
      | some headUpdates =>
          obtain ⟨value, hValue, hSingleton⟩ :=
            evalRawActionCore_assign_success fuel environment field rhs headUpdates hHead
          cases hTail : List.mapM (evalRawActionCore (fuel + 1) environment)
              (tail.map fun pair => rawAssign pair.1 pair.2) with
          | none => simp [hHead, hTail] at hMap
          | some tailParts =>
              simp [hHead, hTail] at hMap
              cases hMap
              obtain ⟨tailUpdates, hTailEval, hTailParts⟩ :=
                ih (parts := tailParts) hTail
              refine ⟨(field, value) :: tailUpdates,
                RuntimeAssignmentsEvaluate.cons rfl hValue hTailEval, ?_⟩
              simp [hSingleton, hTailParts]

/-- Core-level inversion for an `actionAll` literal assignment list. The
    validator wrapper adds only uniqueness/write-target checks; this theorem
    exposes the selected component RHS evaluations before those checks. -/
theorem evalRawActionCore_actionAll_assignment_list_success (fuel : Nat)
    (environment : RuntimeEnvironment)
    (assignments : List (String × RawExpr)) (updates : RuntimeUpdates)
    (hRun : evalRawActionCore (fuel + 2) environment
      (rawApp "actionAll"
        (assignments.map fun pair => rawAssign pair.1 pair.2)) = some updates) :
    RuntimeAssignmentsEvaluate fuel environment assignments updates := by
  simp only [evalRawActionCore, rawApp] at hRun
  cases hParts : List.mapM (evalRawActionCore (fuel + 1) environment)
      (assignments.map fun pair => rawAssign pair.1 pair.2) with
  | none => simp [hParts] at hRun
  | some parts =>
      simp [hParts] at hRun
      have hMerge : mergeRuntimeUpdates parts = some updates := hRun
      obtain ⟨componentUpdates, hAssignments, hPartsEq⟩ :=
        evalRawActionCore_assignment_mapM_success fuel environment assignments parts hParts
      have hFlatten : parts.flatten = updates := by
        unfold mergeRuntimeUpdates at hMerge
        simp at hMerge
        exact hMerge.2
      have hComponentFlatten : parts.flatten = componentUpdates := by
        rw [hPartsEq]
        exact flatten_map_singletons componentUpdates
      have hUpdates : componentUpdates = updates := hComponentFlatten.symm.trans hFlatten
      cases hUpdates
      exact hAssignments

/-- A successful conditional containing two literal assignment-list branches
    evaluates exactly one branch and returns that branch's ordered RHS
    evaluations. This composes branch selection with arbitrary-length
    `actionAll` value semantics. -/
theorem evalRawActionCore_ite_assignment_branches_success (fuel : Nat)
    (environment : RuntimeEnvironment) (condition : RawExpr)
    (yesAssignments noAssignments : List (String × RawExpr))
    (updates : RuntimeUpdates)
    (hRun : evalRawActionCore (fuel + 4) environment
      (rawApp "ite" [condition,
        rawApp "actionAll"
          (yesAssignments.map fun pair => rawAssign pair.1 pair.2),
        rawApp "actionAll"
          (noAssignments.map fun pair => rawAssign pair.1 pair.2)]) = some updates) :
    (evalRawTerm (fuel + 3) environment condition = some (.bool true) ∧
      RuntimeAssignmentsEvaluate (fuel + 1) environment yesAssignments updates) ∨
    (evalRawTerm (fuel + 3) environment condition = some (.bool false) ∧
      RuntimeAssignmentsEvaluate (fuel + 1) environment noAssignments updates) := by
  obtain hSelected := evalRawActionCore_ite_success_branch (fuel + 3)
    environment condition
    (rawApp "actionAll" (yesAssignments.map fun pair => rawAssign pair.1 pair.2))
    (rawApp "actionAll" (noAssignments.map fun pair => rawAssign pair.1 pair.2))
    updates hRun
  rcases hSelected with hTrue | hFalse
  · exact Or.inl ⟨hTrue.1,
      evalRawActionCore_actionAll_assignment_list_success (fuel + 1) environment
        yesAssignments updates hTrue.2⟩
  · exact Or.inr ⟨hFalse.1,
      evalRawActionCore_actionAll_assignment_list_success (fuel + 1) environment
        noAssignments updates hFalse.2⟩

/-- Any successful finite-runtime `actionAll` built from a literal list of
    distinct-target assignments evaluates every RHS in the same pre-state and
    returns exactly those values in source order. This is the arbitrary-length
    inversion counterpart to `evalRawAction_actionAll_assignment_list`. -/
theorem evalRawAction_actionAll_assignment_list_success (fuel : Nat)
    (environment : RuntimeEnvironment)
    (assignments : List (String × RawExpr)) (updates : RuntimeUpdates)
    (hRun : evalRawAction (fuel + 2) environment
      (rawApp "actionAll"
        (assignments.map fun pair => rawAssign pair.1 pair.2)) = some updates) :
    RuntimeAssignmentsEvaluate fuel environment assignments updates := by
  unfold evalRawAction at hRun
  cases hCore : evalRawActionCore (fuel + 2) environment
      (rawApp "actionAll"
        (assignments.map fun pair => rawAssign pair.1 pair.2)) with
  | none => simp [hCore] at hRun
  | some coreUpdates =>
      simp [hCore] at hRun
      rcases hRun with ⟨_hChecks, rfl⟩
      have hCore' : evalRawActionCore (fuel + 2) environment
          (rawApp "actionAll"
            (assignments.map fun pair => rawAssign pair.1 pair.2)) = some coreUpdates := hCore
      simp only [evalRawActionCore, rawApp] at hCore'
      cases hParts : List.mapM (evalRawActionCore (fuel + 1) environment)
          (assignments.map fun pair => rawAssign pair.1 pair.2) with
      | none => simp [hParts] at hCore'
      | some parts =>
          simp [hParts] at hCore'
          have hMerge : mergeRuntimeUpdates parts = some coreUpdates := hCore'
          have ⟨componentUpdates, hAssignments, hPartsEq⟩ :=
            evalRawActionCore_assignment_mapM_success fuel environment assignments parts hParts
          have hFlatten : parts.flatten = coreUpdates := by
            unfold mergeRuntimeUpdates at hMerge
            simp at hMerge
            exact hMerge.2
          have hComponentFlatten : parts.flatten = componentUpdates := by
            rw [hPartsEq]
            exact flatten_map_singletons componentUpdates
          have hUpdates : componentUpdates = coreUpdates := hComponentFlatten.symm.trans hFlatten
          cases hUpdates
          exact hAssignments

/-- Each source assignment in a successful assignment-list evaluation has a
    corresponding emitted update with the same target and evaluated RHS. -/
theorem runtimeAssignmentsEvaluate_member
    {fuel : Nat} {environment : RuntimeEnvironment}
    {assignments : List (String × RawExpr)} {updates : RuntimeUpdates}
    (hEval : RuntimeAssignmentsEvaluate fuel environment assignments updates)
    (assignment : String × RawExpr) (hMember : assignment ∈ assignments) :
    ∃ update, update ∈ updates ∧ assignment.1 = update.1 ∧
      evalRawTerm fuel environment assignment.2 = some update.2 := by
  induction hEval with
  | nil => simp at hMember
  | @cons head update tail tailUpdates hField hValue hTail ih =>
      rcases List.mem_cons.mp hMember with hHead | hTailMember
      · subst assignment
        exact ⟨update, by simp, hField, hValue⟩
      · obtain ⟨tailUpdate, hTailUpdate, hTarget, hTerm⟩ := ih hTailMember
        exact ⟨tailUpdate, List.mem_cons_of_mem update hTailUpdate, hTarget, hTerm⟩

/-- Lift conditional/list inversion to the resulting state: any assignment in
    the selected branch has its pre-state RHS value in the post-state. -/
theorem evalRawActionCore_ite_assignment_branch_lookup (fuel : Nat)
    (environment : RuntimeEnvironment) (condition : RawExpr)
    (yesAssignments noAssignments : List (String × RawExpr))
    (updates : RuntimeUpdates) (field : String) (rhs : RawExpr)
    (hRun : evalRawActionCore (fuel + 4) environment
      (rawApp "ite" [condition,
        rawApp "actionAll"
          (yesAssignments.map fun pair => rawAssign pair.1 pair.2),
        rawApp "actionAll"
          (noAssignments.map fun pair => rawAssign pair.1 pair.2)]) = some updates) :
    (evalRawTerm (fuel + 3) environment condition = some (.bool true) ∧
      ((field, rhs) ∈ yesAssignments →
      ∃ value, evalRawTerm (fuel + 1) environment rhs = some value ∧
        runtimeLookup (applyRuntimeUpdates environment updates) field = some value)) ∨
    (evalRawTerm (fuel + 3) environment condition = some (.bool false) ∧
      ((field, rhs) ∈ noAssignments →
      ∃ value, evalRawTerm (fuel + 1) environment rhs = some value ∧
        runtimeLookup (applyRuntimeUpdates environment updates) field = some value)) := by
  obtain hSelected := evalRawActionCore_ite_success_branch (fuel + 3)
    environment condition
    (rawApp "actionAll" (yesAssignments.map fun pair => rawAssign pair.1 pair.2))
    (rawApp "actionAll" (noAssignments.map fun pair => rawAssign pair.1 pair.2))
    updates hRun
  rcases hSelected with hTrue | hFalse
  · refine Or.inl ⟨hTrue.1, ?_⟩
    intro hMember
    have hValues := evalRawActionCore_actionAll_assignment_list_success (fuel + 1)
      environment yesAssignments updates hTrue.2
    obtain ⟨update, hUpdate, hTarget, hValue⟩ :=
      runtimeAssignmentsEvaluate_member hValues (field, rhs) hMember
    have hUnique := evalRawActionCore_actionAll_success_unique (fuel + 2) environment
      (RawExprList.ofList (yesAssignments.map fun pair => rawAssign pair.1 pair.2))
      updates (by
        change evalRawActionCore (fuel + 3) environment
          (.app "actionAll" (RawExprList.ofList
            (yesAssignments.map fun pair => rawAssign pair.1 pair.2))) = some updates
        exact hTrue.2)
    rcases update with ⟨updateField, updateValue⟩
    change field = updateField at hTarget
    have hUpdate' : (field, updateValue) ∈ updates := by
      rw [hTarget]
      exact hUpdate
    have hLookup := runtimeLookup_applyUpdates_of_member_unique environment updates
      field updateValue hUnique hUpdate'
    exact ⟨updateValue, hValue, hLookup⟩
  · refine Or.inr ⟨hFalse.1, ?_⟩
    intro hMember
    have hValues := evalRawActionCore_actionAll_assignment_list_success (fuel + 1)
      environment noAssignments updates hFalse.2
    obtain ⟨update, hUpdate, hTarget, hValue⟩ :=
      runtimeAssignmentsEvaluate_member hValues (field, rhs) hMember
    have hUnique := evalRawActionCore_actionAll_success_unique (fuel + 2) environment
      (RawExprList.ofList (noAssignments.map fun pair => rawAssign pair.1 pair.2))
      updates (by
        change evalRawActionCore (fuel + 3) environment
          (.app "actionAll" (RawExprList.ofList
            (noAssignments.map fun pair => rawAssign pair.1 pair.2))) = some updates
        exact hFalse.2)
    rcases update with ⟨updateField, updateValue⟩
    change field = updateField at hTarget
    have hUpdate' : (field, updateValue) ∈ updates := by
      rw [hTarget]
      exact hUpdate
    have hLookup := runtimeLookup_applyUpdates_of_member_unique environment updates
      field updateValue hUnique hUpdate'
    exact ⟨updateValue, hValue, hLookup⟩

/-- The path/write extractor records literal `actionAll` assignment branches
    of a conditional in the same order and with the same guard polarity as
    the evaluator. -/
theorem rawActionPathAssignments_ite_actionAll_assignments_exact
    (condition : RawExpr) (yesAssignments noAssignments : List (String × RawExpr)) :
    rawActionPathAssignments
      (rawApp "ite" [condition,
        rawApp "actionAll" (yesAssignments.map fun pair => rawAssign pair.1 pair.2),
        rawApp "actionAll" (noAssignments.map fun pair => rawAssign pair.1 pair.2)]) =
      [([condition], yesAssignments), ([rawNot condition], noAssignments)] := by
  have assignmentsAt (assignments : List (String × RawExpr)) :
      rawActionPathAssignmentsFuel 4095
        (.app "actionAll" (RawExprList.ofList
          (assignments.map fun pair => rawAssign pair.1 pair.2))) = [([], assignments)] := by
    change rawArgsActionPathAssignmentsFuel 4095
      (RawExprList.ofList (assignments.map fun pair => rawAssign pair.1 pair.2)) = _
    have hRaw : assignments.map (fun pair => rawAssign pair.1 pair.2) =
        assignments.map rawPathAssignmentExpr := by
      simp [rawAssign, rawApp, rawPathAssignmentExpr, RawExprList.ofList]
    rw [hRaw, rawArgsActionPathAssignmentsFuel_literalAssignments 4093]
  have hYes := assignmentsAt yesAssignments
  have hNo := assignmentsAt noAssignments
  change rawActionPathAssignmentsFuel 4096
      (.app "ite" (.cons condition (.cons
        (.app "actionAll" (RawExprList.ofList
          (yesAssignments.map fun pair => rawAssign pair.1 pair.2))) (.cons
        (.app "actionAll" (RawExprList.ofList
          (noAssignments.map fun pair => rawAssign pair.1 pair.2))) .nil)))) = _
  simp only [rawActionPathAssignmentsFuel]
  change ((rawActionPathAssignmentsFuel 4095
      (.app "actionAll" (RawExprList.ofList
        (yesAssignments.map fun pair => rawAssign pair.1 pair.2)))).map
        (fun (path, assignments) => (condition :: path, assignments))) ++
    ((rawActionPathAssignmentsFuel 4095
      (.app "actionAll" (RawExprList.ofList
        (noAssignments.map fun pair => rawAssign pair.1 pair.2)))).map
        (fun (path, assignments) =>
          (rawNot condition :: path, assignments))) = _
  have hYes' := hYes
  have hNo' := hNo
  simp only [rawActionPathAssignmentsFuel] at hYes' hNo'
  rw [show rawActionPathAssignmentsFuel 4095
      (.app "actionAll" (RawExprList.ofList
        (yesAssignments.map fun pair => rawAssign pair.1 pair.2))) =
        [([], yesAssignments)] by simpa [rawActionPathAssignmentsFuel] using hYes',
      show rawActionPathAssignmentsFuel 4095
      (.app "actionAll" (RawExprList.ofList
        (noAssignments.map fun pair => rawAssign pair.1 pair.2))) =
        [([], noAssignments)] by simpa [rawActionPathAssignmentsFuel] using hNo']
  rfl

/-- For a successful finite conditional with literal assignment lists in its
    branches, the syntactic path selected by the condition is present in the
    extracted path summary, and every selected assignment has the evaluated
    RHS in the post-state. -/
theorem evalRawActionCore_ite_actionAll_path_lookup (fuel : Nat)
    (environment : RuntimeEnvironment) (condition : RawExpr)
    (yesAssignments noAssignments : List (String × RawExpr))
    (updates : RuntimeUpdates)
    (hRun : evalRawActionCore (fuel + 4) environment
      (rawApp "ite" [condition,
        rawApp "actionAll" (yesAssignments.map fun pair => rawAssign pair.1 pair.2),
        rawApp "actionAll" (noAssignments.map fun pair => rawAssign pair.1 pair.2)]) = some updates) :
    (evalRawTerm (fuel + 3) environment condition = some (.bool true) ∧
      (∀ field rhs, (field, rhs) ∈ yesAssignments →
        ∃ value, evalRawTerm (fuel + 1) environment rhs = some value ∧
          runtimeLookup (applyRuntimeUpdates environment updates) field = some value) ∧
      ([condition], yesAssignments) ∈
          rawActionPathAssignments
            (rawApp "ite" [condition,
              rawApp "actionAll" (yesAssignments.map fun pair => rawAssign pair.1 pair.2),
              rawApp "actionAll" (noAssignments.map fun pair => rawAssign pair.1 pair.2)])) ∨
    (evalRawTerm (fuel + 3) environment condition = some (.bool false) ∧
      (∀ field rhs, (field, rhs) ∈ noAssignments →
        ∃ value, evalRawTerm (fuel + 1) environment rhs = some value ∧
          runtimeLookup (applyRuntimeUpdates environment updates) field = some value) ∧
      ([rawNot condition], noAssignments) ∈
          rawActionPathAssignments
            (rawApp "ite" [condition,
              rawApp "actionAll" (yesAssignments.map fun pair => rawAssign pair.1 pair.2),
              rawApp "actionAll" (noAssignments.map fun pair => rawAssign pair.1 pair.2)])) := by
  have hPaths := rawActionPathAssignments_ite_actionAll_assignments_exact
    condition yesAssignments noAssignments
  obtain hBranches := evalRawActionCore_ite_assignment_branches_success fuel
    environment condition yesAssignments noAssignments updates hRun
  rcases hBranches with ⟨hCondition, hAssignments⟩ | ⟨hCondition, hAssignments⟩
  · refine Or.inl ⟨hCondition, ?_⟩
    refine ⟨?_, ?_⟩
    · intro field rhs hMember
      have hLookup := evalRawActionCore_ite_assignment_branch_lookup fuel
        environment condition yesAssignments noAssignments updates field rhs hRun
      rcases hLookup with hTrue | hFalse
      · exact hTrue.2 hMember
      · simp [hCondition] at hFalse
    · rw [hPaths]
      simp
  · refine Or.inr ⟨hCondition, ?_⟩
    refine ⟨?_, ?_⟩
    · intro field rhs hMember
      have hLookup := evalRawActionCore_ite_assignment_branch_lookup fuel
        environment condition yesAssignments noAssignments updates field rhs hRun
      rcases hLookup with hTrue | hFalse
      · simp [hCondition] at hTrue
      · exact hFalse.2 hMember
    · rw [hPaths]
      simp

/-- A successful execution of any finite binary conditional tree with
    assignment-list leaves follows a statically extracted guard path. The
    selected list is evaluated in the original pre-state, in source order,
    and yields exactly the runtime updates. -/
inductive RawDecisionPathEvaluates (environment : RuntimeEnvironment) :
    Nat → List (RawExpr × Bool) → Prop where
  | nil (fuel : Nat) : RawDecisionPathEvaluates environment fuel []
  | cons {fuel condition choice decisions}
      (hCondition : evalRawTerm fuel environment condition = some (.bool choice))
      (hTail : RawDecisionPathEvaluates environment (fuel - 1) decisions) :
      RawDecisionPathEvaluates environment fuel ((condition, choice) :: decisions)

theorem rawAssignmentListTree_success_path_correspondence
    (tree : RawAssignmentListTree) :
    ∀ fuel environment updates, tree.height + 2 < fuel →
      evalRawActionCore fuel environment tree.toRawExpr = some updates →
      ∃ path assignments evalFuel decisions,
        fuel = evalFuel + path.length + 2 ∧
        (path, assignments) ∈
          rawActionPathAssignmentsFuel (fuel + 2) tree.toRawExpr ∧
        RuntimeAssignmentsEvaluate evalFuel environment assignments updates ∧
        path = decisions.map rawDecisionGuard ∧
        RawDecisionPathEvaluates environment (fuel - 1) decisions := by
  induction tree with
  | leaf assignments =>
      intro fuel environment updates hHeight hRun
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases fuel with
          | zero => omega
          | succ fuel =>
              have hRun' : evalRawActionCore (fuel + 2) environment
                  (rawApp "actionAll"
                    (assignments.map fun pair => rawAssign pair.1 pair.2)) =
                  some updates := by
                simpa [RawAssignmentListTree.toRawExpr, rawApp,
                  RawExprList.ofList] using hRun
              have hValues := evalRawActionCore_actionAll_assignment_list_success
                fuel environment assignments updates hRun'
              refine ⟨[], assignments, fuel, [], ?_, ?_, hValues, rfl, .nil _⟩
              · simp
              · have hExact := rawActionPathAssignmentsFuel_assignmentListLeaf_exact
                  (fuel + 2) assignments
                have hMember : ([], assignments) ∈
                    rawActionPathAssignmentsFuel (fuel + 4)
                      (RawAssignmentListTree.leaf assignments).toRawExpr := by
                  rw [hExact]
                  simp
                simpa [RawAssignmentListTree.toRawExpr] using hMember
  | @branch condition yes no ihYes ihNo =>
      intro fuel environment updates hHeight hRun
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hChildren : max yes.height no.height + 2 < fuel := by
            simp [RawAssignmentListTree.height] at hHeight
            omega
          have hYes : yes.height + 2 < fuel := by omega
          have hNo : no.height + 2 < fuel := by omega
          have hSelected := evalRawActionCore_ite_success_branch fuel environment
            condition yes.toRawExpr no.toRawExpr updates (by
              simpa [RawAssignmentListTree.toRawExpr, rawApp,
                RawExprList.ofList] using hRun)
          rcases hSelected with ⟨hCondition, hYesRun⟩ | ⟨hCondition, hNoRun⟩
          · obtain ⟨path, assignments, evalFuel, decisions, hFuel, hMember,
                hValues, hPathDecisions, hDecisionEval⟩ :=
              ihYes fuel environment updates hYes hYesRun
            refine ⟨condition :: path, assignments, evalFuel,
              (condition, true) :: decisions, ?_, ?_, hValues, ?_, ?_⟩
            · simp [List.length_cons] at hFuel ⊢
              omega
            · change (condition :: path, assignments) ∈
                ((rawActionPathAssignmentsFuel (fuel + 2) yes.toRawExpr).map
                  fun (guards, writes) => (condition :: guards, writes)) ++
                ((rawActionPathAssignmentsFuel (fuel + 2) no.toRawExpr).map
                  fun (guards, writes) =>
                    (rawApp "not" [condition] :: guards, writes))
              apply List.mem_append_left
              apply List.mem_map.mpr
              exact ⟨(path, assignments), hMember, by simp⟩
            · simp [rawDecisionGuard, hPathDecisions]
            · simpa [Nat.succ_sub_one] using
                RawDecisionPathEvaluates.cons hCondition hDecisionEval

          · obtain ⟨path, assignments, evalFuel, decisions, hFuel, hMember,
                hValues, hPathDecisions, hDecisionEval⟩ :=
              ihNo fuel environment updates hNo hNoRun
            refine ⟨rawApp "not" [condition] :: path, assignments, evalFuel,
              (condition, false) :: decisions, ?_, ?_, hValues, ?_, ?_⟩
            · simp [List.length_cons] at hFuel ⊢
              omega
            · change (rawApp "not" [condition] :: path, assignments) ∈
                ((rawActionPathAssignmentsFuel (fuel + 2) yes.toRawExpr).map
                  fun (guards, writes) => (condition :: guards, writes)) ++
                ((rawActionPathAssignmentsFuel (fuel + 2) no.toRawExpr).map
                  fun (guards, writes) =>
                    (rawApp "not" [condition] :: guards, writes))
              apply List.mem_append_right
              apply List.mem_map.mpr
              exact ⟨(path, assignments), hMember, by simp⟩
            · simp [rawDecisionGuard, hPathDecisions]
            · simpa [Nat.succ_sub_one] using
                RawDecisionPathEvaluates.cons hCondition hDecisionEval

/-- Every successful tree execution returns a duplicate-free update batch.
    Literal assignment-list leaves use the `actionAll` merge check; conditional
    nodes preserve the selected child's uniqueness. -/
theorem rawAssignmentListTree_success_updates_unique
    (tree : RawAssignmentListTree) :
    ∀ fuel environment updates, tree.height + 2 < fuel →
      evalRawActionCore fuel environment tree.toRawExpr = some updates →
      runtimeUpdatesUnique updates = true := by
  induction tree with
  | leaf assignments =>
      intro fuel environment updates hHeight hRun
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases fuel with
          | zero => omega
          | succ fuel =>
              have hRun' : evalRawActionCore (fuel + 2) environment
                  (rawApp "actionAll"
                    (assignments.map fun pair => rawAssign pair.1 pair.2)) =
                  some updates := by
                simpa [RawAssignmentListTree.toRawExpr, rawApp,
                  RawExprList.ofList] using hRun
              apply evalRawActionCore_actionAll_success_unique (fuel + 1)
                environment
                (RawExprList.ofList
                  (assignments.map fun pair => rawAssign pair.1 pair.2)) updates
              simpa [Nat.add_assoc, rawApp, RawExprList.ofList] using hRun'
  | @branch condition yes no ihYes ihNo =>
      intro fuel environment updates hHeight hRun
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hYes : yes.height + 2 < fuel := by
            simp [RawAssignmentListTree.height] at hHeight
            omega
          have hNo : no.height + 2 < fuel := by
            simp [RawAssignmentListTree.height] at hHeight
            omega
          have hSelected := evalRawActionCore_ite_success_branch fuel environment
            condition yes.toRawExpr no.toRawExpr updates (by
              simpa [RawAssignmentListTree.toRawExpr, rawApp,
                RawExprList.ofList] using hRun)
          rcases hSelected with ⟨_hCondition, hYesRun⟩ | ⟨_hCondition, hNoRun⟩
          · exact ihYes fuel environment updates hYes hYesRun
          · exact ihNo fuel environment updates hNo hNoRun

/-- Lift tree path correspondence to concrete state observations: every
    selected leaf assignment has its pre-state RHS value in the update batch,
    and therefore that value is readable from the resulting state. -/
theorem rawAssignmentListTree_success_leaf_assignments_observed
    (tree : RawAssignmentListTree) (fuel : Nat)
    (environment : RuntimeEnvironment) (updates : RuntimeUpdates)
    (hHeight : tree.height + 2 < fuel)
    (hRun : evalRawActionCore fuel environment tree.toRawExpr = some updates) :
    ∃ path assignments evalFuel decisions,
      fuel = evalFuel + path.length + 2 ∧
      (path, assignments) ∈
        rawActionPathAssignmentsFuel (fuel + 2) tree.toRawExpr ∧
      RuntimeAssignmentsEvaluate evalFuel environment assignments updates ∧
      path = decisions.map rawDecisionGuard ∧
      RawDecisionPathEvaluates environment (fuel - 1) decisions ∧
      (∀ field rhs, (field, rhs) ∈ assignments →
        ∃ value, evalRawTerm evalFuel environment rhs = some value ∧
          runtimeLookup (applyRuntimeUpdates environment updates) field = some value) := by
  obtain ⟨path, assignments, evalFuel, decisions, hFuel, hPath, hValues,
    hPathDecisions, hDecisions⟩ :=
      rawAssignmentListTree_success_path_correspondence tree fuel environment
        updates hHeight hRun
  have hUnique := rawAssignmentListTree_success_updates_unique tree fuel
    environment updates hHeight hRun
  refine ⟨path, assignments, evalFuel, decisions, hFuel, hPath, hValues,
    hPathDecisions, hDecisions, ?_⟩
  intro field rhs hMember
  obtain ⟨update, hUpdate, hTarget, hRhs⟩ :=
    runtimeAssignmentsEvaluate_member hValues (field, rhs) hMember
  rcases update with ⟨updateField, value⟩
  change field = updateField at hTarget
  have hUpdate' : (field, value) ∈ updates := by
    rw [hTarget]
    exact hUpdate
  have hObserved := runtimeLookup_applyUpdates_of_member_unique environment
    updates field value hUnique hUpdate'
  exact ⟨value, hRhs, hObserved⟩



/-- Lift the arbitrary-length actionAll value theorem through the runtime
    update fold: after a successful action, every assigned state field holds
    the corresponding RHS value evaluated in the pre-state. -/
theorem runRawAction_actionAll_assignment_lookup (fuel : Nat)
    (environment next : RuntimeEnvironment)
    (assignments : List (String × RawExpr)) (field : String) (rhs : RawExpr)
    (hMember : (field, rhs) ∈ assignments)
    (hRun : runRawAction (fuel + 2) environment
      (rawApp "actionAll"
        (assignments.map fun pair => rawAssign pair.1 pair.2)) = some next) :
    ∃ value, evalRawTerm fuel environment rhs = some value ∧
      runtimeLookup next field = some value := by
  unfold runRawAction at hRun
  cases hAction : evalRawAction (fuel + 2) environment
      (rawApp "actionAll"
        (assignments.map fun pair => rawAssign pair.1 pair.2)) with
  | none => simp [hAction] at hRun
  | some updates =>
      simp [hAction] at hRun
      have hRunState : applyRuntimeUpdates environment updates = next := by
        exact hRun
      have hValues := evalRawAction_actionAll_assignment_list_success fuel environment
        assignments updates hAction
      obtain ⟨update, hUpdate, hTarget, hTerm⟩ :=
        runtimeAssignmentsEvaluate_member hValues (field, rhs) hMember
      obtain ⟨updateField, updateValue⟩ := update
      have hLookup := runRawAction_lookup_of_evaluated_update (fuel + 2) environment
        (rawApp "actionAll" (assignments.map fun pair => rawAssign pair.1 pair.2))
        updates updateField updateValue hAction hUpdate
      obtain ⟨result, hRunResult, hFieldValue⟩ := hLookup
      have hSameResult : result = next := by
        have hResultState : result = applyRuntimeUpdates environment updates := by
          have hSame := Option.some.inj (by
            simpa [runRawAction, hAction] using hRunResult)
          exact hSame.symm
        exact hResultState.trans hRunState
      rw [← hSameResult]
      have hTarget' : field = updateField := hTarget
      refine ⟨updateValue, hTerm, ?_⟩
      rw [hTarget']
      exact hFieldValue

theorem evalRawActionCore_actionAll_assignment_list (fuel : Nat)
    (environment : RuntimeEnvironment)
    (assignments : List (String × RawExpr)) (updates : RuntimeUpdates)
    (hValues : RuntimeAssignmentsEvaluate fuel environment assignments updates)
    (hUnique : runtimeUpdatesUnique updates = true) :
    evalRawActionCore (fuel + 2) environment
      (rawApp "actionAll"
        (assignments.map fun (field, value) => rawAssign field value)) =
      some updates := by
  have hMap : List.mapM (evalRawActionCore (fuel + 1) environment)
      (assignments.map fun (field, value) => rawAssign field value) =
      some (updates.map fun (field, value) => [(field, value)]) := by
    induction hValues with
    | nil => rfl
    | @cons assignment update assignments updates hField hTerm hTail ih =>
        rcases assignment with ⟨assignmentField, expression⟩
        rcases update with ⟨updateField, value⟩
        cases hField
        change evalRawTerm fuel environment expression = some value at hTerm
        simp only [runtimeUpdatesUnique, Bool.and_eq_true] at hUnique
        have hUniqueTail := hUnique.2
        change evalRawTerm fuel environment expression = some value at hTerm
        have hHead : evalRawActionCore (fuel + 1) environment
            (rawAssign assignmentField expression) = some [(assignmentField, value)] := by
          simp [evalRawActionCore, rawAssign, rawApp, RawExprList.ofList,
            RawExprList.toList, hTerm]
        simp only [List.mapM_cons, List.map_cons]
        simp [hHead, ih hUniqueTail]
  have hFlatten := flatten_map_singletons updates
  have hMerge : mergeRuntimeUpdates
      (updates.map fun (field, value) => [(field, value)]) = some updates := by
    simp [mergeRuntimeUpdates, hUnique, hFlatten]
  simp only [evalRawActionCore, rawApp, RawExprList.toList_ofList]
  rw [hMap]
  simp [hMerge]

theorem evalRawAction_actionAll_assignment_list (fuel : Nat)
    (environment : RuntimeEnvironment)
    (assignments : List (String × RawExpr)) (updates : RuntimeUpdates)
    (hValues : RuntimeAssignmentsEvaluate fuel environment assignments updates)
    (hUnique : runtimeUpdatesUnique updates = true)
    (hMatches : runtimeUpdatesMatchAssignments
      (rawApp "actionAll"
        (assignments.map fun (field, value) => rawAssign field value)) updates = true) :
    evalRawAction (fuel + 2) environment
      (rawApp "actionAll"
        (assignments.map fun (field, value) => rawAssign field value)) =
      some updates := by
  unfold evalRawAction
  rw [evalRawActionCore_actionAll_assignment_list fuel environment
    assignments updates hValues hUnique]
  simp [hMatches, hUnique]

theorem project_actionAll_two_history_appends
    (field₁ counter₁ field₂ counter₂ : String) (item₁ item₂ : RawExpr)
    (hCounter₁ : historyCounterField field₁ = some counter₁)
    (hCounter₂ : historyCounterField field₂ = some counter₂) :
    projectProofExprFuel 3
      (rawApp "actionAll" [
        rawAssign field₁ (rawApp "append" [rawN field₁, item₁]),
        rawAssign field₂ (rawApp "append" [rawN field₂, item₂])]) =
    some (rawApp "actionAll" [
      rawAssign counter₁ (rawAdd (rawN counter₁) (rawInt 1)),
      rawAssign counter₂ (rawAdd (rawN counter₂) (rawInt 1))]) := by
  have hField₁ : field₁ ≠ "effectTrace" := by
    intro h
    subst field₁
    simp [historyCounterField, historyStateField] at hCounter₁
  have hField₂ : field₂ ≠ "effectTrace" := by
    intro h
    subst field₂
    simp [historyCounterField, historyStateField] at hCounter₂
  simp [projectProofExprFuel, projectProofActionArgsFuel, rawAssignmentField?, rawApp, rawAssign,
    rawN, rawAdd, rawInt, RawExprList.ofList, hCounter₁, hCounter₂,
    hField₁, hField₂]

theorem projectProofExprFuel_history_append_assignment_at (fuel : Nat)
    (field counter : String) (item : RawExpr)
    (hCounter : historyCounterField field = some counter) :
    projectProofExprFuel (fuel + 1)
      (rawAssign field (rawApp "append" [rawN field, item])) =
      some (rawAssign counter (rawAdd (rawN counter) (rawInt 1))) := by
  cases fuel with
  | zero => exact projectProofExprFuel_history_append_assignment field counter item hCounter
  | succ fuel =>
      have hField : field ≠ "effectTrace" := by
        intro hEffect
        subst field
        simp [historyCounterField, historyStateField] at hCounter
      simp [projectProofExprFuel, rawAssign, rawApp, rawN, rawAdd, rawInt,
        RawExprList.ofList, hCounter, hField]

theorem projectProofActionArgsFuel_history_append_batch (fuel : Nat)
    (appends : List RuntimeHistoryAppend)
    (hCounter : ∀ append, append ∈ appends →
      historyCounterField append.field = some append.counter) :
    projectProofActionArgsFuel (fuel + 2)
      (RawExprList.ofList (appends.map fun append =>
        rawAssign append.field (rawApp "append" [rawN append.field, append.itemExpr]))) =
    some (RawExprList.ofList (appends.map fun append =>
      rawAssign append.counter (rawAdd (rawN append.counter) (rawInt 1)))) := by
  induction appends generalizing fuel with
  | nil => simp [projectProofActionArgsFuel, RawExprList.ofList]
  | cons head tail ih =>
      have hHeadCounter := hCounter head (by simp)
      have hTailCounter : ∀ append, append ∈ tail →
          historyCounterField append.field = some append.counter := by
        intro append hAppend
        exact hCounter append (List.mem_cons_of_mem head hAppend)
      have hHeadField : head.field ≠ "effectTrace" := by
        intro hEffect
        rw [hEffect] at hHeadCounter
        simp [historyCounterField, historyStateField] at hHeadCounter
      have hHeadProjection := projectProofExprFuel_history_append_assignment_at
        fuel head.field head.counter head.itemExpr hHeadCounter
      have hTailProjection := ih fuel hTailCounter
      have hNotSkipped :
          (rawAssignmentField?
            (rawAssign head.field (rawApp "append" [rawN head.field, head.itemExpr])) ==
            some "effectTrace") = false := by
        simp [rawAssignmentField?, rawAssign, rawApp, rawN, RawExprList.ofList,
          hHeadField]
      change projectProofActionArgsFuel (fuel + 2)
          (.cons (rawAssign head.field (rawApp "append" [rawN head.field, head.itemExpr]))
            (RawExprList.ofList (tail.map fun append =>
              rawAssign append.field (rawApp "append" [rawN append.field, append.itemExpr])))) =
        some (.cons (rawAssign head.counter (rawAdd (rawN head.counter) (rawInt 1)))
          (RawExprList.ofList (tail.map fun append =>
            rawAssign append.counter (rawAdd (rawN append.counter) (rawInt 1)))))
      simp [projectProofActionArgsFuel, hNotSkipped,
        hHeadProjection, hTailProjection]

theorem projectProofExprFuel_history_append_batch (appends : List RuntimeHistoryAppend)
    (hCounter : ∀ append, append ∈ appends →
      historyCounterField append.field = some append.counter) :
    projectProofExprFuel rawExprDecodeFuelBound
      (rawApp "actionAll" (appends.map fun append =>
        rawAssign append.field (rawApp "append" [rawN append.field, append.itemExpr]))) =
    some (rawApp "actionAll" (appends.map fun append =>
      rawAssign append.counter (rawAdd (rawN append.counter) (rawInt 1)))) := by
  have hArguments := projectProofActionArgsFuel_history_append_batch
    4093 appends hCounter
  have hArguments' : projectProofActionArgsFuel 4095
      (RawExprList.ofList (appends.map fun append =>
        rawAssign append.field (rawApp "append" [rawN append.field, append.itemExpr]))) =
      some (RawExprList.ofList (appends.map fun append =>
        rawAssign append.counter (rawAdd (rawN append.counter) (rawInt 1)))) := by
    simpa using hArguments
  change projectProofExprFuel 4096
      (.app "actionAll" (RawExprList.ofList (appends.map fun append =>
        rawAssign append.field (rawApp "append" [rawN append.field, append.itemExpr])))) =
    some (.app "actionAll" (RawExprList.ofList (appends.map fun append =>
      rawAssign append.counter (rawAdd (rawN append.counter) (rawInt 1)))))
  simp only [projectProofExprFuel]
  simp [hArguments']

theorem runtimeHistoryAppendBatch_evaluation_relations
    (full projected : RuntimeEnvironment) (appends : List RuntimeHistoryAppend)
    (hRelated : runtimeHistoryCounterPairsRelated historyCounterPairs full projected)
    (hValid : ∀ append, append ∈ appends →
      (append.field, append.counter) ∈ historyCounterPairs ∧
      runtimeLookup full append.field = some (.sequence append.values))
    (hItems : ∀ append, append ∈ appends →
      evalRawTerm 1 full append.itemExpr = some append.item ∧
      runtimeScalarValues append.values = true ∧ runtimeScalarValue append.item = true) :
    RuntimeAssignmentsEvaluate 2 full
      (appends.map historyAppendSourceAssignment)
      (appends.map historyAppendFullUpdate) ∧
    RuntimeAssignmentsEvaluate 2 projected
      (appends.map historyAppendProofAssignment)
      (appends.map historyAppendCounterUpdate) := by
  revert hValid hItems
  induction appends generalizing full projected with
  | nil =>
      intro _ _
      exact ⟨.nil, .nil⟩
  | cons head tail ih =>
      intro hValid hItems
      obtain ⟨hSelected, hHistory⟩ := hValid head (by simp)
      obtain ⟨hItem, hValuesScalar, hItemScalar⟩ := hItems head (by simp)
      obtain ⟨oldValues, hOldHistory, hCounter⟩ :=
        hRelated (head.field, head.counter) hSelected
      have hSameValues : oldValues = head.values := by
        have hEq := hOldHistory.symm.trans hHistory
        simpa using hEq
      subst oldValues
      have hFullTerm : evalRawTerm 2 full
          (rawApp "append" [rawN head.field, head.itemExpr]) =
          some (.sequence (head.values ++ [head.item])) := by
        simp [evalRawTerm, rawApp, rawN, evalRawOperation, hHistory, hItem,
          hValuesScalar, hItemScalar, RawExprList.ofList, RawExprList.toList]
      have hCounterTerm : evalRawTerm 2 projected
          (rawAdd (rawN head.counter) (rawInt 1)) =
          some (.nat (head.values.length + 1)) := by
        apply evalRawTerm_iadd
        · simpa [evalRawTerm, rawN] using hCounter
        · simp [evalRawTerm, rawInt]
      have hValidTail : ∀ append, append ∈ tail →
          (append.field, append.counter) ∈ historyCounterPairs ∧
          runtimeLookup full append.field = some (.sequence append.values) := by
        intro append hAppend
        exact hValid append (List.mem_cons_of_mem head hAppend)
      have hItemsTail : ∀ append, append ∈ tail →
          evalRawTerm 1 full append.itemExpr = some append.item ∧
          runtimeScalarValues append.values = true ∧ runtimeScalarValue append.item = true := by
        intro append hAppend
        exact hItems append (List.mem_cons_of_mem head hAppend)
      have hTail := ih full projected hRelated hValidTail hItemsTail
      exact ⟨RuntimeAssignmentsEvaluate.cons rfl hFullTerm hTail.1,
        RuntimeAssignmentsEvaluate.cons rfl hCounterTerm hTail.2⟩

def historyAppendSourceAssignments (appends : List RuntimeHistoryAppend) :=
  appends.map historyAppendSourceAssignment

def historyAppendProofAssignments (appends : List RuntimeHistoryAppend) :=
  appends.map historyAppendProofAssignment

def historyAppendSourceAction (appends : List RuntimeHistoryAppend) : RawExpr :=
  rawApp "actionAll" (historyAppendSourceAssignments appends |>.map
    fun (field, expression) => rawAssign field expression)

def historyAppendProofAction (appends : List RuntimeHistoryAppend) : RawExpr :=
  rawApp "actionAll" (historyAppendProofAssignments appends |>.map
    fun (field, expression) => rawAssign field expression)

theorem finite_history_append_success_implies_distinct
    (full : RuntimeEnvironment) (appends : List RuntimeHistoryAppend)
    (hSourceEval : evalRawAction 4 full (historyAppendSourceAction appends) =
      some (appends.map historyAppendFullUpdate)) :
    List.Pairwise (fun (left right : RuntimeHistoryAppend) => left.field ≠ right.field) appends := by
  have hUnique := evalRawAction_actionAll_success_unique 3 full
    (historyAppendSourceAssignments appends)
    (appends.map historyAppendFullUpdate) (by
      simpa [historyAppendSourceAction] using hSourceEval)
  exact historyAppendFullUpdates_unique_fields appends hUnique

theorem rawAssignmentsFuel_assign_mem (fuel : Nat) (field : String) (value : RawExpr) :
    (field, value) ∈ rawAssignmentsFuel (fuel + 1) (rawAssign field value) := by
  simp [rawAssignmentsFuel, rawAssign, rawApp, RawExprList.ofList]

theorem rawArgsAssignmentsFuel_ofList_map_assign (fuel : Nat)
    (assignments : List (String × RawExpr)) :
    rawArgsAssignmentsFuel (fuel + 1)
        (RawExprList.ofList (assignments.map fun pair => rawAssign pair.1 pair.2)) =
      assignments.flatMap fun pair => rawAssignmentsFuel fuel (rawAssign pair.1 pair.2) := by
  induction assignments with
  | nil => rfl
  | cons head tail ih => simp [RawExprList.ofList, rawArgsAssignmentsFuel, ih]

theorem rawAssignmentTargets_actionAll_assignments_contains
    (assignments : List (String × RawExpr)) (field : String) (value : RawExpr)
    (hMember : (field, value) ∈ assignments) :
    field ∈ rawAssignmentTargets (rawApp "actionAll"
      (assignments.map fun pair => rawAssign pair.1 pair.2)) := by
  have hExtracted : (field, value) ∈ rawAssignmentsFuel 4095 (rawAssign field value) := by
    exact rawAssignmentsFuel_assign_mem 4094 field value
  have hFlatMap : (field, value) ∈ assignments.flatMap
      (fun pair => rawAssignmentsFuel 4095 (rawAssign pair.1 pair.2)) := by
    apply List.mem_flatMap.mpr
    exact ⟨(field, value), hMember, hExtracted⟩
  have hArgs : rawArgsAssignmentsFuel rawExprDecodeFuelBound
      (RawExprList.ofList (assignments.map fun pair => rawAssign pair.1 pair.2)) =
      assignments.flatMap (fun pair => rawAssignmentsFuel 4095 (rawAssign pair.1 pair.2)) :=
    by simpa [rawExprDecodeFuelBound] using
      (rawArgsAssignmentsFuel_ofList_map_assign 4095 assignments)
  have hRaw : (field, value) ∈ rawAssignments
      (rawApp "actionAll" (assignments.map fun pair => rawAssign pair.1 pair.2)) := by
    change (field, value) ∈ rawArgsAssignmentsFuel rawExprDecodeFuelBound
      (RawExprList.ofList (assignments.map fun pair => rawAssign pair.1 pair.2))
    rw [hArgs]
    exact hFlatMap
  exact List.mem_map.mpr ⟨(field, value), hRaw, rfl⟩

theorem runtimeUpdatesMatchAssignments_actionAll
    (assignments : List (String × RawExpr)) (updates : RuntimeUpdates)
    (hTargets : ∀ update, update ∈ updates →
      ∃ value, (update.1, value) ∈ assignments) :
    runtimeUpdatesMatchAssignments
      (rawApp "actionAll" (assignments.map fun pair => rawAssign pair.1 pair.2))
      updates = true := by
  unfold runtimeUpdatesMatchAssignments
  apply List.all_eq_true.mpr
  intro update hUpdate
  apply List.contains_iff_mem.mpr
  obtain ⟨value, hValue⟩ := hTargets update hUpdate
  exact rawAssignmentTargets_actionAll_assignments_contains
    assignments update.1 value hValue

theorem finite_history_append_batch_actionAll_simulation
    (full projected : RuntimeEnvironment) (appends : List RuntimeHistoryAppend)
    (hRelated : runtimeHistoryCounterPairsRelated historyCounterPairs full projected)
    (hValid : ∀ append, append ∈ appends →
      (append.field, append.counter) ∈ historyCounterPairs ∧
      runtimeLookup full append.field = some (.sequence append.values))
    (hItems : ∀ append, append ∈ appends →
      evalRawTerm 1 full append.itemExpr = some append.item ∧
      runtimeScalarValues append.values = true ∧ runtimeScalarValue append.item = true)
    (hDistinct : List.Pairwise (fun left right => left.field ≠ right.field) appends) :
    projectProofExprFuel rawExprDecodeFuelBound (historyAppendSourceAction appends) =
      some (historyAppendProofAction appends) ∧
    evalRawAction (2 + 2) full (historyAppendSourceAction appends) =
      some (appends.map historyAppendFullUpdate) ∧
    evalRawAction (2 + 2) projected (historyAppendProofAction appends) =
      some (appends.map historyAppendCounterUpdate) ∧
    runtimeHistoryCounterPairsRelated historyCounterPairs
      (applyRuntimeUpdates full (appends.map historyAppendFullUpdate))
      (applyRuntimeUpdates projected (appends.map historyAppendCounterUpdate)) := by
  have hCounterNames : ∀ append, append ∈ appends →
      historyCounterField append.field = some append.counter := by
    intro append hAppend
    obtain ⟨hSelected, _⟩ := hValid append hAppend
    obtain ⟨hHistoryField, hCounterName⟩ :=
      historyCounterPairs_mem_spec (append.field, append.counter) hSelected
    change append.counter = append.field ++ "Count" at hCounterName
    simp [historyCounterField, hHistoryField, hCounterName]
  have hProjection := projectProofExprFuel_history_append_batch appends hCounterNames
  have hEvaluations := runtimeHistoryAppendBatch_evaluation_relations
    full projected appends hRelated hValid hItems
  have hFullUnique := runtimeUpdatesUnique_of_pairwise_fields
    (appends.map historyAppendFullUpdate)
    (historyAppendFullUpdates_pairwise appends hDistinct)
  have hProofUnique := runtimeUpdatesUnique_of_pairwise_fields
    (appends.map historyAppendCounterUpdate)
    (historyAppendCounterUpdates_pairwise full appends hValid hDistinct)
  have hFullMatches : runtimeUpdatesMatchAssignments (historyAppendSourceAction appends)
      (appends.map historyAppendFullUpdate) = true := by
    have hMatched := runtimeUpdatesMatchAssignments_actionAll
      (historyAppendSourceAssignments appends)
      (appends.map historyAppendFullUpdate) (by
        intro update hUpdate
        rcases List.mem_map.mp hUpdate with ⟨append, hAppend, hEq⟩
        subst update
        exact ⟨(historyAppendSourceAssignment append).2,
          List.mem_map.mpr ⟨append, hAppend, rfl⟩⟩)
    simpa [historyAppendSourceAction, historyAppendSourceAssignments,
      List.map_map, rawApp, RawExprList.ofList] using hMatched
  have hProofMatches : runtimeUpdatesMatchAssignments (historyAppendProofAction appends)
      (appends.map historyAppendCounterUpdate) = true := by
    have hMatched := runtimeUpdatesMatchAssignments_actionAll
      (historyAppendProofAssignments appends)
      (appends.map historyAppendCounterUpdate) (by
        intro update hUpdate
        rcases List.mem_map.mp hUpdate with ⟨append, hAppend, hEq⟩
        subst update
        exact ⟨(historyAppendProofAssignment append).2,
          List.mem_map.mpr ⟨append, hAppend, rfl⟩⟩)
    simpa [historyAppendProofAction, historyAppendProofAssignments,
      List.map_map, rawApp, RawExprList.ofList] using hMatched
  have hFullEvaluation := evalRawAction_actionAll_assignment_list 2 full
    (historyAppendSourceAssignments appends)
    (appends.map historyAppendFullUpdate) hEvaluations.1 hFullUnique hFullMatches
  have hProofEvaluation := evalRawAction_actionAll_assignment_list 2 projected
    (historyAppendProofAssignments appends)
    (appends.map historyAppendCounterUpdate) hEvaluations.2 hProofUnique hProofMatches
  have hPost := applyRuntimeHistoryAppendBatch_preserves_relation
    full projected appends hRelated hValid hDistinct
  have hSourceAction : historyAppendSourceAction appends =
      rawApp "actionAll" (appends.map fun append =>
        rawAssign append.field (rawApp "append" [rawN append.field, append.itemExpr])) := by
    unfold historyAppendSourceAction historyAppendSourceAssignments
    rw [List.map_map]
    apply congrArg (fun args : RawExprList => RawExpr.app "actionAll" args)
    apply congrArg RawExprList.ofList
    apply List.map_congr_left
    intro append _
    rfl
  have hProofAction : historyAppendProofAction appends =
      rawApp "actionAll" (appends.map fun append =>
        rawAssign append.counter (rawAdd (rawN append.counter) (rawInt 1))) := by
    unfold historyAppendProofAction historyAppendProofAssignments
    rw [List.map_map]
    apply congrArg (fun args : RawExprList => RawExpr.app "actionAll" args)
    apply congrArg RawExprList.ofList
    apply List.map_congr_left
    intro append _
    rfl
  have hProjection' : projectProofExprFuel rawExprDecodeFuelBound
      (historyAppendSourceAction appends) = some (historyAppendProofAction appends) := by
    rw [hSourceAction, hProofAction]
    exact hProjection
  exact ⟨hProjection', hFullEvaluation, hProofEvaluation, hPost⟩

/-- Whenever a finite source history-update action is accepted by the runtime,
    its own uniqueness guard supplies the no-duplicate-field premise. The AST
    projection and the counter-side action then succeed with related post-states. -/
theorem finite_history_append_batch_actionAll_simulation_of_source_success
    (full projected : RuntimeEnvironment) (appends : List RuntimeHistoryAppend)
    (hRelated : runtimeHistoryCounterPairsRelated historyCounterPairs full projected)
    (hValid : ∀ append, append ∈ appends →
      (append.field, append.counter) ∈ historyCounterPairs ∧
      runtimeLookup full append.field = some (.sequence append.values))
    (hItems : ∀ append, append ∈ appends →
      evalRawTerm 1 full append.itemExpr = some append.item ∧
      runtimeScalarValues append.values = true ∧ runtimeScalarValue append.item = true)
    (hSourceEval : evalRawAction 4 full (historyAppendSourceAction appends) =
      some (appends.map historyAppendFullUpdate)) :
    projectProofExprFuel rawExprDecodeFuelBound (historyAppendSourceAction appends) =
      some (historyAppendProofAction appends) ∧
    evalRawAction 4 projected (historyAppendProofAction appends) =
      some (appends.map historyAppendCounterUpdate) ∧
    runtimeHistoryCounterPairsRelated historyCounterPairs
      (applyRuntimeUpdates full (appends.map historyAppendFullUpdate))
      (applyRuntimeUpdates projected (appends.map historyAppendCounterUpdate)) := by
  have hDistinct := finite_history_append_success_implies_distinct full appends hSourceEval
  have hSimulation := finite_history_append_batch_actionAll_simulation
    full projected appends hRelated hValid hItems hDistinct
  exact ⟨hSimulation.1, hSimulation.2.2.1, hSimulation.2.2.2⟩

/-- A chain of individually checked finite history-append `actionAll` transitions.
    The environments at each step are connected by the exact simultaneous updates
    produced by `finite_history_append_batch_actionAll_simulation`. -/
inductive FiniteHistoryAppendChain : RuntimeEnvironment → RuntimeEnvironment →
    RuntimeEnvironment → RuntimeEnvironment → Prop where
  | nil (full projected : RuntimeEnvironment) :
      FiniteHistoryAppendChain full projected full projected
  | cons {full projected finalFull finalProjected : RuntimeEnvironment}
      (appends : List RuntimeHistoryAppend)
      (hValid : ∀ append, append ∈ appends →
        (append.field, append.counter) ∈ historyCounterPairs ∧
        runtimeLookup full append.field = some (.sequence append.values))
      (hItems : ∀ append, append ∈ appends →
        evalRawTerm 1 full append.itemExpr = some append.item ∧
        runtimeScalarValues append.values = true ∧ runtimeScalarValue append.item = true)
      (hSourceEval : evalRawAction 4 full (historyAppendSourceAction appends) =
        some (appends.map historyAppendFullUpdate))
      (tail : FiniteHistoryAppendChain
        (applyRuntimeUpdates full (appends.map historyAppendFullUpdate))
        (applyRuntimeUpdates projected (appends.map historyAppendCounterUpdate))
        finalFull finalProjected) :
      FiniteHistoryAppendChain full projected finalFull finalProjected

/-- Finite history/count abstraction remains related after any finite sequence
    of supported append batches. Every source action must succeed, its fields
    must be supported and present, and its item expressions must evaluate to
    scalar values in that step's pre-state. Pairwise distinct targets follow
    from the source evaluator's successful `actionAll` uniqueness check. -/
theorem finite_history_append_chain_preserves_relation
    {initialFull initialProjected finalFull finalProjected : RuntimeEnvironment}
    (chain : FiniteHistoryAppendChain initialFull initialProjected finalFull finalProjected)
    (hInitial : runtimeHistoryCounterPairsRelated historyCounterPairs
      initialFull initialProjected) :
    runtimeHistoryCounterPairsRelated historyCounterPairs finalFull finalProjected := by
  induction chain with
  | nil _ _ => exact hInitial
  | cons appends hValid hItems hSourceEval tail ih =>
      have hBatch := finite_history_append_batch_actionAll_simulation_of_source_success
        _ _ appends hInitial hValid hItems hSourceEval
      exact ih hBatch.2.2

theorem runtime_actionAll_two_history_appends_preserve
    (full projected : RuntimeEnvironment)
    (field₁ counter₁ field₂ counter₂ : String)
    (values₁ values₂ : List RuntimeValue) (item₁ item₂ : RawExpr)
    (itemValue₁ itemValue₂ : RuntimeValue)
    (hRelated : runtimeHistoryCounterPairsRelated historyCounterPairs full projected)
    (hSelected₁ : (field₁, counter₁) ∈ historyCounterPairs)
    (hSelected₂ : (field₂, counter₂) ∈ historyCounterPairs)
    (hCounterName₁ : historyCounterField field₁ = some counter₁)
    (hCounterName₂ : historyCounterField field₂ = some counter₂)
    (hDistinct : field₁ ≠ field₂)
    (hHistory₁ : runtimeLookup full field₁ = some (.sequence values₁))
    (hHistory₂ : runtimeLookup full field₂ = some (.sequence values₂))
    (hFullTerm₁ : evalRawTerm 2 full
      (rawApp "append" [rawN field₁, item₁]) =
        some (.sequence (values₁ ++ [itemValue₁])))
    (hFullTerm₂ : evalRawTerm 2 full
      (rawApp "append" [rawN field₂, item₂]) =
        some (.sequence (values₂ ++ [itemValue₂])))
    (hProjectedTerm₁ : evalRawTerm 2 projected
      (rawAdd (rawN counter₁) (rawInt 1)) =
        some (.nat (values₁.length + 1)))
    (hProjectedTerm₂ : evalRawTerm 2 projected
      (rawAdd (rawN counter₂) (rawInt 1)) =
        some (.nat (values₂.length + 1))) :
    projectProofExprFuel 3
      (rawApp "actionAll" [
        rawAssign field₁ (rawApp "append" [rawN field₁, item₁]),
        rawAssign field₂ (rawApp "append" [rawN field₂, item₂])]) =
      some (rawApp "actionAll" [
        rawAssign counter₁ (rawAdd (rawN counter₁) (rawInt 1)),
        rawAssign counter₂ (rawAdd (rawN counter₂) (rawInt 1))]) ∧
    ∃ fullUpdates projectedUpdates,
      evalRawAction 4 full
        (rawApp "actionAll" [
          rawAssign field₁ (rawApp "append" [rawN field₁, item₁]),
          rawAssign field₂ (rawApp "append" [rawN field₂, item₂])]) =
          some fullUpdates ∧
      evalRawAction 4 projected
        (rawApp "actionAll" [
          rawAssign counter₁ (rawAdd (rawN counter₁) (rawInt 1)),
          rawAssign counter₂ (rawAdd (rawN counter₂) (rawInt 1))]) =
          some projectedUpdates ∧
      runtimeHistoryCounterPairsRelated historyCounterPairs
        (applyRuntimeUpdates full fullUpdates)
        (applyRuntimeUpdates projected projectedUpdates) := by
  refine ⟨project_actionAll_two_history_appends field₁ counter₁ field₂ counter₂
      item₁ item₂ hCounterName₁ hCounterName₂, ?_⟩
  have hFullEval := evalRawAction_actionAll_two_assignments 2 full field₁ field₂
    (rawApp "append" [rawN field₁, item₁])
    (rawApp "append" [rawN field₂, item₂])
    (.sequence (values₁ ++ [itemValue₁]))
    (.sequence (values₂ ++ [itemValue₂])) hFullTerm₁ hFullTerm₂ hDistinct
  have hProjectedEval := evalRawAction_actionAll_two_assignments 2 projected
    counter₁ counter₂ (rawAdd (rawN counter₁) (rawInt 1))
    (rawAdd (rawN counter₂) (rawInt 1))
    (.nat (values₁.length + 1)) (.nat (values₂.length + 1))
    hProjectedTerm₁ hProjectedTerm₂ (by
      intro hSame
      have hFieldSame := (historyCounterPairs_unique_at field₁ counter₁ hSelected₁
        (field₂, counter₂) hSelected₂).mpr hSame.symm
      exact hDistinct hFieldSame.symm)
  have hRelated₁ := historyCounterPairs_append_update full projected
    field₁ counter₁ values₁ itemValue₁ hRelated hSelected₁ hHistory₁
  have hHistory₂After₁ : runtimeLookup
      (runtimeSet full field₁ (.sequence (values₁ ++ [itemValue₁]))) field₂ =
      some (.sequence values₂) := by
    rw [runtimeSet_preserves_other_field full field₁ field₂
      (.sequence (values₁ ++ [itemValue₁])) (Ne.symm hDistinct)]
    exact hHistory₂
  have hRelated₂ := historyCounterPairs_append_update
    (runtimeSet full field₁ (.sequence (values₁ ++ [itemValue₁])))
    (runtimeSet projected counter₁ (.nat (values₁.length + 1)))
    field₂ counter₂ values₂ itemValue₂ hRelated₁ hSelected₂ hHistory₂After₁
  refine ⟨[(field₁, .sequence (values₁ ++ [itemValue₁])),
      (field₂, .sequence (values₂ ++ [itemValue₂]))],
    [(counter₁, .nat (values₁.length + 1)),
      (counter₂, .nat (values₂.length + 1))], hFullEval, hProjectedEval, ?_⟩
  simpa [applyRuntimeUpdates] using hRelated₂

/-- `actionAll` evaluates every right-hand side against the same pre-state,
    then commits the pair of non-conflicting assignments together. -/
theorem runtime_actionAll_assignments_are_simultaneous :
    runRawAction 6 [("x", .nat 2)]
      (rawApp "actionAll" [
        rawAssign "x" (rawAdd (rawN "x") (rawInt 1)),
        rawAssign "y" (rawN "x")]) =
      some [("x", .nat 3), ("y", .nat 2)] := by
  simp [runRawAction, evalRawAction, evalRawActionCore, runtimeUpdatesMatchAssignments,
    rawAssignmentTargets, rawAssignments, rawAssignmentsFuel, rawArgsAssignmentsFuel,
    rawExprDecodeFuelBound, evalRawTerm, rawApp, rawAssign, rawAdd,
    rawN, rawInt, RawExprList.ofList, RawExprList.toList, evalRawOperation,
    runtimeLookup, mergeRuntimeUpdates, runtimeUpdatesUnique, applyRuntimeUpdates,
    runtimeSet]

theorem runtime_actionAll_rejects_duplicate_updates
    (environment : RuntimeEnvironment) (value : Nat) :
    evalRawAction 10 environment
      (rawApp "actionAll" [rawAssign "used" (rawInt value),
        rawAssign "used" (rawInt value)]) = none := by
  unfold evalRawAction
  simp [evalRawActionCore, rawAssign, rawApp, RawExprList.ofList,
    RawExprList.toList, mergeRuntimeUpdates, runtimeUpdatesUnique, evalRawTerm,
    rawInt]

theorem evalRawGuard_manager_permission (environment : GuardEnvironment) :
    evalRawGuard environment (rawEq (rawN "actor") (rawN "manager")) =
      some (environment.actorId == 10) := by
  simp [evalRawGuard, evalGuardScalar, rawEq, rawN, rawApp,
    RawExprList.ofList]

theorem evalRawGuard_peer_permission (environment : GuardEnvironment) :
    evalRawGuard environment (rawEq (rawN "actor") (rawN "peer")) =
      some (environment.actorId == 11) := by
  simp [evalRawGuard, evalGuardScalar, rawEq, rawN, rawApp,
    RawExprList.ofList]

theorem evalRawGuard_owner_identity (environment : GuardEnvironment) :
    evalRawGuard environment (rawEq (rawN "actor") (rawN "owner")) =
      some (environment.actorId == 1) := by
  simp [evalRawGuard, evalGuardScalar, rawEq, rawN, rawApp,
    RawExprList.ofList]

theorem evalRawGuard_not_owner (environment : GuardEnvironment) :
    evalRawGuard environment (rawNeq (rawN "actor") (rawN "owner")) =
      some (!(environment.actorId == 1)) := by
  simp [evalRawGuard, evalGuardScalar, rawNeq, rawN, rawApp,
    RawExprList.ofList, guardScalar_natural_ne]
  cases h : environment.actorId == 1 <;> simp_all

theorem evalRawGuard_first_request (environment : GuardEnvironment) :
    evalRawGuard environment (rawEq (rawN "request") (rawN "first")) =
      some (environment.requestId == 1) := by
  simp [evalRawGuard, evalGuardScalar, rawEq, rawN, rawApp,
    RawExprList.ofList]

theorem evalRawGuard_request_exists (environment : GuardEnvironment) :
    evalRawGuard environment (rawIn (rawN "request") (rawN "requestRows")) =
      some environment.hasRequestRow := by
  rfl

theorem evalRawGuard_request_approved (environment : GuardEnvironment) :
    evalRawGuard environment (rawIn (rawN "request") (rawN "approved")) =
      some environment.alreadyApproved := by
  rfl

theorem evalRawGuard_not_approved (environment : GuardEnvironment) :
    evalRawGuard environment (rawNot (rawIn (rawN "request") (rawN "approved"))) =
      some (!environment.alreadyApproved) := by
  rfl

theorem evalRawGuard_not_request_exists (environment : GuardEnvironment) :
    evalRawGuard environment (rawNot (rawIn (rawN "request") (rawN "requestRows"))) =
      some (!environment.hasRequestRow) := by
  rfl

theorem evalRawGuard_within_balance (environment : GuardEnvironment) :
    evalRawGuard environment rawWithinBalance =
      some (decide (environment.used + environment.requestDays ≤ environment.total)) := by
  rfl

theorem evalRawGuard_over_balance (environment : GuardEnvironment) :
    evalRawGuard environment rawOverBalance =
      some (decide (environment.used + environment.requestDays > environment.total)) := by
  rfl

theorem evalRawGuard_approve_leaf_precondition (environment : GuardEnvironment) :
    ((evalRawGuard environment (rawEq (rawN "actor") (rawN "manager")) == some true) &&
    (evalRawGuard environment (rawIn (rawN "request") (rawN "requestRows")) == some true) &&
    (evalRawGuard environment (rawNot (rawIn (rawN "request") (rawN "approved"))) == some true) &&
    (evalRawGuard environment rawWithinBalance == some true)) =
      ((environment.actorId == 10) && environment.hasRequestRow &&
        !environment.alreadyApproved &&
        decide (environment.used + environment.requestDays ≤ environment.total)) := by
  rw [evalRawGuard_manager_permission, evalRawGuard_request_exists,
    evalRawGuard_not_approved, evalRawGuard_within_balance]
  rfl

theorem evalRawGuard_reject_leaf_precondition (environment : GuardEnvironment) :
    ((evalRawGuard environment (rawEq (rawN "actor") (rawN "manager")) == some true) &&
    (evalRawGuard environment (rawIn (rawN "request") (rawN "requestRows")) == some true) &&
    (evalRawGuard environment (rawNot (rawIn (rawN "request") (rawN "approved"))) == some true) &&
    (evalRawGuard environment rawOverBalance == some true)) =
      ((environment.actorId == 10) && environment.hasRequestRow &&
        !environment.alreadyApproved &&
        decide (environment.used + environment.requestDays > environment.total)) := by
  rw [evalRawGuard_manager_permission, evalRawGuard_request_exists,
    evalRawGuard_not_approved, evalRawGuard_over_balance]
  rfl

theorem evalRawGuard_create_reject_precondition (environment : GuardEnvironment) :
    ((evalRawGuard environment (rawEq (rawN "actor") (rawN "owner")) == some true) &&
      (evalRawGuard environment (rawNot (rawIn (rawN "request") (rawN "requestRows"))) == some true) &&
      (evalRawGuard environment rawOverBalance == some true)) =
    ((environment.actorId == 1) && !environment.hasRequestRow &&
      decide (environment.used + environment.requestDays > environment.total)) := by
  rw [evalRawGuard_owner_identity, evalRawGuard_not_request_exists,
    evalRawGuard_over_balance]
  rfl

theorem evalRawGuard_retry_precondition (environment : GuardEnvironment) :
    ((evalRawGuard environment (rawEq (rawN "actor") (rawN "manager")) == some true) &&
      (evalRawGuard environment (rawIn (rawN "request") (rawN "requestRows")) == some true) &&
      (evalRawGuard environment (rawIn (rawN "request") (rawN "approved")) == some true)) =
    ((environment.actorId == 10) && environment.hasRequestRow && environment.alreadyApproved) := by
  rw [evalRawGuard_manager_permission, evalRawGuard_request_exists,
    evalRawGuard_request_approved]
  rfl

theorem evalRawGuard_deny_precondition (environment : GuardEnvironment) :
    ((evalRawGuard environment (rawEq (rawN "actor") (rawN "peer")) == some true) &&
      (evalRawGuard environment (rawIn (rawN "request") (rawN "requestRows")) == some true)) =
    ((environment.actorId == 11) && environment.hasRequestRow) := by
  rw [evalRawGuard_peer_permission, evalRawGuard_request_exists]
  rfl

/-- The accepted guard denotation selects the same state/status branch as the
    Lean transcription of the emitted Quint approval action. -/
theorem evaluated_approval_guard_selects_quint_approval
    (environment : GuardEnvironment) (state : Rails.ApplicationWorld.State)
    (row : Rails.RequestCreation.RequestRow) (total : Nat)
    (hApprovedState : environment.alreadyApproved = decide (row.id ∈ state.approvedRequestIds))
    (hUsed : environment.used = state.usedDays)
    (hRequestDays : environment.requestDays = row.requestedDays)
    (hTotal : environment.total = total)
    (hFound : state.requests.find? (fun candidate => candidate.id == row.id) = some row)
    (hEligible :
      ((evalRawGuard environment (rawEq (rawN "actor") (rawN "manager")) == some true) &&
        (evalRawGuard environment (rawIn (rawN "request") (rawN "requestRows")) == some true) &&
        (evalRawGuard environment (rawNot (rawIn (rawN "request") (rawN "approved"))) == some true) &&
        (evalRawGuard environment rawWithinBalance == some true)) = true) :
    Rails.QuintCorrespondence.quintApprovalTemplateAction 10 total row.id state =
      ({ state with usedDays := state.usedDays + row.requestedDays, approvedRequestIds := state.approvedRequestIds ++ [row.id] }, 200) := by
  rw [evalRawGuard_approve_leaf_precondition] at hEligible
  simp only [Bool.and_eq_true] at hEligible
  rcases hEligible with ⟨⟨⟨_hManager, _hRow⟩, hNotApproved⟩, hWithin⟩
  have hNotApprovedState : row.id ∉ state.approvedRequestIds := by
    simp [hApprovedState] at hNotApproved
    exact hNotApproved
  have hFits : state.usedDays + row.requestedDays ≤ total := by
    simpa [hUsed, hRequestDays, hTotal] using of_decide_eq_true hWithin
  simp [Rails.QuintCorrespondence.quintApprovalTemplateAction, hFound,
    hNotApprovedState, hFits]

theorem evaluated_retry_guard_selects_quint_retry
    (environment : GuardEnvironment) (state : Rails.ApplicationWorld.State)
    (row : Rails.RequestCreation.RequestRow) (total : Nat)
    (hApprovedState : environment.alreadyApproved = decide (row.id ∈ state.approvedRequestIds))
    (hFound : state.requests.find? (fun candidate => candidate.id == row.id) = some row)
    (hEligible :
      ((evalRawGuard environment (rawEq (rawN "actor") (rawN "manager")) == some true) &&
        (evalRawGuard environment (rawIn (rawN "request") (rawN "requestRows")) == some true) &&
        (evalRawGuard environment (rawIn (rawN "request") (rawN "approved")) == some true)) = true) :
    Rails.QuintCorrespondence.quintApprovalTemplateAction environment.actorId total row.id state =
      (state, 200) := by
  rw [evalRawGuard_retry_precondition] at hEligible
  simp only [Bool.and_eq_true] at hEligible
  rcases hEligible with ⟨⟨hManager, _hRow⟩, hIsApproved⟩
  have hActor : environment.actorId = 10 := by
    exact beq_iff_eq.mp hManager
  have hRequestApproved : row.id ∈ state.approvedRequestIds := by
    have hApproved : environment.alreadyApproved = true := by simpa using hIsApproved
    have hMembership : decide (row.id ∈ state.approvedRequestIds) = true := by
      rw [← hApprovedState]
      exact hApproved
    exact of_decide_eq_true hMembership
  simp [Rails.QuintCorrespondence.quintApprovalTemplateAction, hFound,
    hActor, hRequestApproved]

theorem evaluated_deny_guard_selects_quint_forbidden
    (environment : GuardEnvironment) (state : Rails.ApplicationWorld.State)
    (row : Rails.RequestCreation.RequestRow) (total : Nat)
    (hFound : state.requests.find? (fun candidate => candidate.id == row.id) = some row)
    (hEligible :
      ((evalRawGuard environment (rawEq (rawN "actor") (rawN "peer")) == some true) &&
        (evalRawGuard environment (rawIn (rawN "request") (rawN "requestRows")) == some true)) = true) :
    Rails.QuintCorrespondence.quintApprovalTemplateAction environment.actorId total row.id state =
      (state, 403) := by
  rw [evalRawGuard_deny_precondition] at hEligible
  simp only [Bool.and_eq_true] at hEligible
  have hActor : environment.actorId = 11 := by
    exact beq_iff_eq.mp hEligible.1
  simp [Rails.QuintCorrespondence.quintApprovalTemplateAction, hFound, hActor]

theorem quintApprovalTemplateAction_rejects_over_balance
    (actorId total requestId : Nat) (state : Rails.ApplicationWorld.State)
    (row : Rails.RequestCreation.RequestRow)
    (hActor : actorId = 10) (hNotApproved : requestId ∉ state.approvedRequestIds)
    (hOver : state.usedDays + row.requestedDays > total)
    (hFound : state.requests.find? (fun candidate => candidate.id == requestId) = some row) :
    Rails.QuintCorrespondence.quintApprovalTemplateAction actorId total requestId state =
      (state, 422) := by
  subst actorId
  simp [Rails.QuintCorrespondence.quintApprovalTemplateAction, hFound,
    hNotApproved, Nat.not_le.mpr hOver]

theorem quintCreateTemplateAction_rejects_fresh_over_balance
    (total requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State)
    (hFresh : requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id)
    (hOver : state.usedDays + requestDays > total) :
    Rails.QuintCorrespondence.quintCreateTemplateAction total requestDays requestId key state =
      (state, 422) := by
  simp [Rails.QuintCorrespondence.quintCreateTemplateAction, hFresh,
    Nat.not_le.mpr hOver]

theorem evaluated_create_reject_guard_selects_quint_rejection
    (environment : GuardEnvironment) (requestId requestDays total : Nat)
    (state : Rails.ApplicationWorld.State) (key : String)
    (hRowEnvironment : environment.hasRequestRow =
      decide (requestId ∈ state.requests.map Rails.RequestCreation.RequestRow.id))
    (hUsed : environment.used = state.usedDays)
    (hDays : environment.requestDays = requestDays)
    (hTotal : environment.total = total)
    (hEligible :
      ((evalRawGuard environment (rawEq (rawN "actor") (rawN "owner")) == some true) &&
        (evalRawGuard environment (rawNot (rawIn (rawN "request") (rawN "requestRows"))) == some true) &&
        (evalRawGuard environment rawOverBalance == some true)) = true) :
    Rails.QuintCorrespondence.quintCreateTemplateAction total requestDays requestId key state =
      (state, 422) := by
  rw [evalRawGuard_create_reject_precondition] at hEligible
  simp only [Bool.and_eq_true] at hEligible
  rcases hEligible with ⟨⟨_hOwner, hNoRow⟩, hOver⟩
  have hRowFlagFalse : environment.hasRequestRow = false := by
    simpa using hNoRow
  have hFresh : requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id := by
    intro hPresent
    have hPresentBool : decide (requestId ∈ state.requests.map Rails.RequestCreation.RequestRow.id) = true :=
      by simp [hPresent]
    rw [← hRowEnvironment, hRowFlagFalse] at hPresentBool
    contradiction
  have hOverBalance : state.usedDays + requestDays > total := by
    simpa [hUsed, hDays, hTotal] using of_decide_eq_true hOver
  exact quintCreateTemplateAction_rejects_fresh_over_balance total requestDays
    requestId key state hFresh hOverBalance

def actionGuardsMatch (root : Json) (actionName : String) (expected : List RawExpr) : Bool :=
  match actionRawExpression root actionName with
  | none => false
  | some expression => decide (rawActionGuards expression = expected)

def leafActionGuardsRecognized (root : Json) : Bool :=
  expectedActionGuards.all fun (actionName, expected) =>
    actionGuardsMatch root actionName expected

theorem leafActionPathWriteFieldsRecognized_sound (root : Json)
    (h : leafActionPathWriteFieldsRecognized root = true) :
    ∀ actionName expected, (actionName, expected) ∈ expectedActionPathWriteFields →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        ((rawActionPathAssignments expression).map fun (_, writes) => writes.map Prod.fst) =
          expected := by
  intro actionName expected hEntry
  have hAll := List.all_eq_true.mp h
  have hOne := hAll (actionName, expected) hEntry
  change actionPathWriteFieldsMatch root actionName expected = true at hOne
  cases hExpression : actionRawExpression root actionName with
  | none => simp [actionPathWriteFieldsMatch, hExpression] at hOne
  | some expression =>
      have hEq : decide
          (((rawActionPathAssignments expression).map fun (_, writes) => writes.map Prod.fst) =
            expected) = true := by
        simpa [actionPathWriteFieldsMatch, hExpression] using hOne
      exact ⟨expression, rfl, of_decide_eq_true hEq⟩

theorem leafActionGuardPathsRecognized_sound (root : Json)
    (h : leafActionGuardPathsRecognized root = true) :
    ∀ actionName expected, (actionName, expected) ∈ expectedActionGuardPaths →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        rawActionGuardPaths expression = expected := by
  intro actionName expected hEntry
  have hAll := List.all_eq_true.mp h
  have hOne := hAll (actionName, expected) hEntry
  change actionGuardPathsMatch root actionName expected = true at hOne
  cases hExpression : actionRawExpression root actionName with
  | none => simp [actionGuardPathsMatch, hExpression] at hOne
  | some expression =>
      have hEq : decide (rawActionGuardPaths expression = expected) = true := by
        simpa [actionGuardPathsMatch, hExpression] using hOne
      exact ⟨expression, rfl, of_decide_eq_true hEq⟩

theorem leafActionGuardsRecognized_sound (root : Json)
    (h : leafActionGuardsRecognized root = true) :
    ∀ actionName expected, (actionName, expected) ∈ expectedActionGuards →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        rawActionGuards expression = expected := by
  intro actionName expected hEntry
  have hAll := List.all_eq_true.mp h
  have hOne := hAll (actionName, expected) hEntry
  change actionGuardsMatch root actionName expected = true at hOne
  cases hExpression : actionRawExpression root actionName with
  | none => simp [actionGuardsMatch, hExpression] at hOne
  | some expression =>
      have hEq : decide (rawActionGuards expression = expected) = true := by
        simpa [actionGuardsMatch, hExpression] using hOne
      exact ⟨expression, rfl, of_decide_eq_true hEq⟩

theorem recognized_leaf_action_guards_evaluable (root : Json)
    (environment : GuardEnvironment) (hRecognized : leafActionGuardsRecognized root = true) :
    ∀ actionName guards, (actionName, guards) ∈ expectedActionGuards →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        rawActionGuards expression = guards ∧
        ∀ guard, guard ∈ guards →
          ∃ value, evalRawGuard environment guard = some value := by
  intro actionName guards hEntry
  obtain ⟨expression, hExpression, hGuards⟩ :=
    leafActionGuardsRecognized_sound root hRecognized actionName guards hEntry
  refine ⟨expression, hExpression, hGuards, ?_⟩
  intro guard hGuard
  have hAll := List.all_eq_true.mp
    (expectedActionGuardsEvaluable_sound environment)
  have hAction := hAll (actionName, guards) hEntry
  have hGuardEvaluable := (List.all_eq_true.mp hAction) guard hGuard
  cases hEvaluation : evalRawGuard environment guard with
  | none => simp [hEvaluation] at hGuardEvaluable
  | some value => exact ⟨value, rfl⟩

theorem recognized_leaf_action_guards_match_runtime (root : Json)
    (environment : GuardEnvironment) (hRecognized : leafActionGuardsRecognized root = true) :
    ∀ actionName guards, (actionName, guards) ∈ expectedActionGuards →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        rawActionGuards expression = guards ∧
        ∀ guard, guard ∈ guards → ∃ value,
          evalRawGuard environment guard = some value ∧
          evalRawTerm 10 (guardRuntimeEnvironment environment) guard = some (.bool value) := by
  intro actionName guards hEntry
  obtain ⟨expression, hExpression, hGuards⟩ :=
    leafActionGuardsRecognized_sound root hRecognized actionName guards hEntry
  refine ⟨expression, hExpression, hGuards, ?_⟩
  intro guard hGuard
  have hConsistency := List.all_eq_true.mp
    (expectedActionGuardsRuntimeConsistent_sound environment)
  have hAction := hConsistency (actionName, guards) hEntry
  have hOne := (List.all_eq_true.mp hAction) guard hGuard
  cases hGuardValue : evalRawGuard environment guard with
  | none => simp [hGuardValue] at hOne
  | some value =>
      cases hRuntimeValue : evalRawTerm 10 (guardRuntimeEnvironment environment) guard with
      | none => simp [hGuardValue, hRuntimeValue] at hOne
      | some runtimeValue =>
          cases runtimeValue with
          | bool actual =>
              have hEq : (value == actual) = true := by
                simpa [expectedActionGuardsRuntimeConsistent, hGuardValue,
                  hRuntimeValue] using hOne
              have hValues : value = actual := beq_iff_eq.mp hEq
              exact ⟨value, rfl, by simp [hValues]⟩
          | _ => simp [hGuardValue, hRuntimeValue] at hOne

/-- For every guard in an accepted leaf action contract, a true result from
    the guard-level specification selects the true branch in the raw AST
    interpreter running over the corresponding concrete finite environment. -/
theorem recognized_leaf_guard_selects_true_branch (root : Json)
    (environment : GuardEnvironment) (hRecognized : leafActionGuardsRecognized root = true)
    (actionName : String) (guards : List RawExpr)
    (hAction : (actionName, guards) ∈ expectedActionGuards)
    (guard : RawExpr) (hGuard : guard ∈ guards)
    (yes no : RawExpr)
    (hTrue : evalRawGuard environment guard = some true) :
    evalRawActionCore 11 (guardRuntimeEnvironment environment)
      (rawApp "ite" [guard, yes, no]) =
      evalRawActionCore 10 (guardRuntimeEnvironment environment) yes := by
  obtain ⟨_, _, _, hMatches⟩ := recognized_leaf_action_guards_match_runtime
    root environment hRecognized actionName guards hAction
  obtain ⟨value, hOracle, hRuntime⟩ := hMatches guard hGuard
  rw [hOracle] at hTrue
  have hValue : value = true := Option.some.inj hTrue
  rw [hValue] at hRuntime
  exact evalRawActionCore_ite_true 10 (guardRuntimeEnvironment environment)
    guard yes no hRuntime

/-- The false-result counterpart of
    `recognized_leaf_guard_selects_true_branch`. -/
theorem recognized_leaf_guard_selects_false_branch (root : Json)
    (environment : GuardEnvironment) (hRecognized : leafActionGuardsRecognized root = true)
    (actionName : String) (guards : List RawExpr)
    (hAction : (actionName, guards) ∈ expectedActionGuards)
    (guard : RawExpr) (hGuard : guard ∈ guards)
    (yes no : RawExpr)
    (hFalse : evalRawGuard environment guard = some false) :
    evalRawActionCore 11 (guardRuntimeEnvironment environment)
      (rawApp "ite" [guard, yes, no]) =
      evalRawActionCore 10 (guardRuntimeEnvironment environment) no := by
  obtain ⟨_, _, _, hMatches⟩ := recognized_leaf_action_guards_match_runtime
    root environment hRecognized actionName guards hAction
  obtain ⟨value, hOracle, hRuntime⟩ := hMatches guard hGuard
  rw [hOracle] at hFalse
  have hValue : value = false := Option.some.inj hFalse
  rw [hValue] at hRuntime
  exact evalRawActionCore_ite_false 10 (guardRuntimeEnvironment environment)
    guard yes no hRuntime

def rawAppend (name : String) (value : RawExpr) : RawExpr :=
  rawApp "append" [rawN name, value]

def historyAssignmentSet (status : Nat) (used : RawExpr) (operation : String)
    (includesRequest : Bool) : List (String × RawExpr) :=
  let base := if includesRequest then [
    ("trace", rawAppend "trace" (rawN "request")),
    ("actorTrace", rawAppend "actorTrace" (rawN "actor")),
    ("dayTrace", rawAppend "dayTrace" (rawN "requestDays"))
  ] else [
    ("trace", rawN "trace"), ("actorTrace", rawN "actorTrace"), ("dayTrace", rawN "dayTrace")
  ]
  base ++ [
    ("statusHistory", rawAppend "statusHistory" (rawInt status)),
    ("usedHistory", rawAppend "usedHistory" used),
    ("actorHistory", if includesRequest then rawAppend "actorHistory" (rawN "actor") else rawN "actorHistory"),
    ("requestHistory", if includesRequest then rawAppend "requestHistory" (rawN "request") else rawN "requestHistory"),
    ("operationHistory", rawAppend "operationHistory" (.string operation)),
    ("operationRequestHistory", rawAppend "operationRequestHistory" (rawN "request")),
    ("operationActorHistory", rawAppend "operationActorHistory" (rawN "actor")),
    ("operationDayHistory", rawAppend "operationDayHistory" (rawN "requestDays"))
  ]

def expectedHistoryAssignments : List (String × List (String × RawExpr)) :=
  let approvalSame := historyAssignmentSet 200 (rawN "used") "approve" true
  let approvalUpdate := historyAssignmentSet 200 (rawAdd (rawN "used") (rawN "requestDays")) "approve" true
  let rejectApproval := historyAssignmentSet 422 (rawN "used") "approve" true
  let retryApproval := historyAssignmentSet 200 (rawN "used") "approve" true
  let denyApproval := historyAssignmentSet 403 (rawN "used") "approve" true
  let createReplay := historyAssignmentSet 200 (rawN "used") "create_request" false
  let create := historyAssignmentSet 201 (rawN "used") "create_request" false
  let rejectCreate := historyAssignmentSet 422 (rawN "used") "create_request" false
  [
    ("approve", approvalSame ++ approvalUpdate),
    ("reject", rejectApproval),
    ("retryApprove", retryApproval),
    ("denyApproval", denyApproval),
    ("createRequest", createReplay ++ create),
    ("rejectCreate", rejectCreate),
    ("seedRequest", create)
  ]

def historyAssignmentsMatch (root : Json) (actionName : String)
    (expected : List (String × RawExpr)) : Bool :=
  match actionRawExpression root actionName with
  | none => false
  | some expression => decide (projectHistoryAssignments expression = expected)

def approveLeafContract : List RawExpr := [
  rawEq (rawN "actor") (rawN "manager"),
  rawIn (rawN "request") (rawN "requestRows"),
  rawApp "not" [rawIn (rawN "request") (rawN "approved")],
  rawWithinBalance,
  rawAssign "used" (rawAdd (rawN "used") (rawN "requestDays")),
  rawAssign "lastStatus" (rawInt 200),
  rawAssign "approved" (rawApp "union" [rawN "approved", rawApp "Set" [rawN "request"]]),
  rawEffectAppend ["request_read", "employee_read", "transaction_begin", "employee_read",
    "request_read", "employee_update", "request_update", "audit_insert", "transaction_commit"]]

def rejectApprovalLeafContract : List RawExpr := [
  rawOverBalance,
  rawAssign "used" (rawN "used"),
  rawAssign "lastStatus" (rawInt 422),
  rawAssign "approved" (rawN "approved"),
  rawEffectAppend ["request_read", "employee_read", "transaction_begin", "employee_read",
    "request_read", "audit_insert", "transaction_commit"]]

def retryApprovalLeafContract : List RawExpr := [
  rawIn (rawN "request") (rawN "approved"),
  rawAssign "used" (rawN "used"),
  rawAssign "lastStatus" (rawInt 200),
  rawAssign "approved" (rawN "approved"),
  rawEffectAppend ["request_read", "employee_read", "transaction_begin", "employee_read",
    "request_read", "transaction_commit"]]

def denyApprovalLeafContract : List RawExpr := [
  rawEq (rawN "actor") (rawN "peer"),
  rawIn (rawN "request") (rawN "requestRows"),
  rawAssign "used" (rawN "used"),
  rawAssign "lastStatus" (rawInt 403),
  rawAssign "approved" (rawN "approved"),
  rawEffectAppend ["request_read", "employee_read"]]

def createLeafContract : List RawExpr := [
  rawWithinBalance,
  rawAssign "used" (rawN "used"),
  rawAssign "lastStatus" (rawInt 201),
  rawAssign "requestRows" (rawApp "union" [rawN "requestRows", rawApp "Set" [rawN "request"]]),
  rawEffectAppend ["employee_read", "transaction_begin", "employee_read", "request_read",
    "request_insert", "audit_insert", "transaction_commit"],
  rawEffectAppend ["employee_read", "transaction_begin", "employee_read", "request_read",
    "transaction_commit"]]

def rejectCreateLeafContract : List RawExpr := [
  rawOverBalance,
  rawAssign "used" (rawN "used"),
  rawAssign "lastStatus" (rawInt 422),
  rawAssign "requestRows" (rawN "requestRows"),
  rawEffectAppend ["employee_read", "transaction_begin", "employee_read", "request_read",
    "transaction_commit"]]

def seedRequestLeafContract : List RawExpr := [
  rawApp "not" [rawIn (rawN "request") (rawN "requestRows")],
  rawAssign "lastStatus" (rawInt 201),
  rawAssign "requestRows" (rawApp "union" [rawN "requestRows", rawApp "Set" [rawN "request"]]),
  rawEffectAppend ["employee_read", "transaction_begin", "employee_read", "request_read",
    "request_insert", "audit_insert", "transaction_commit"]]

def noChangeBusinessAssignments (status : Nat) (effects : List String) :
    List (String × RawExpr) := [
  ("used", rawN "used"), ("lastStatus", rawInt status), ("approved", rawN "approved"),
  ("approverFirst", rawN "approverFirst"), ("approverSecond", rawN "approverSecond"),
  ("requestRows", rawN "requestRows"), ("requestKeyFirst", rawN "requestKeyFirst"),
  ("requestKeySecond", rawN "requestKeySecond"), ("transactionDepth", rawN "transactionDepth"),
  ("effectTrace", rawEffectAppend effects)]

def expectedBusinessAssignments : List (String × List (String × RawExpr)) :=
  let increment := ("used", rawAdd (rawN "used") (rawN "requestDays"))
  let sameUsed := ("used", rawN "used")
  let sameApproved := ("approved", rawN "approved")
  let sameRows := ("requestRows", rawN "requestRows")
  let sameApproverFirst := ("approverFirst", rawN "approverFirst")
  let sameApproverSecond := ("approverSecond", rawN "approverSecond")
  let sameKeyFirst := ("requestKeyFirst", rawN "requestKeyFirst")
  let sameKeySecond := ("requestKeySecond", rawN "requestKeySecond")
  let sameTransactionDepth := ("transactionDepth", rawN "transactionDepth")
  let addApproved := ("approved", rawApp "union" [rawN "approved", rawApp "Set" [rawN "request"]])
  let addRequest := ("requestRows", rawApp "union" [rawN "requestRows", rawApp "Set" [rawN "request"]])
  let approveFirst := ("approverFirst", rawApp "ite" [
    rawEq (rawN "request") (rawN "first"), rawN "actor", rawN "approverFirst"])
  let approveSecond := ("approverSecond", rawApp "ite" [
    rawEq (rawN "request") (rawN "second"), rawN "actor", rawN "approverSecond"])
  let keyFirst := ("requestKeyFirst", rawApp "ite" [
    rawEq (rawN "request") (rawN "first"), rawN "key", rawN "requestKeyFirst"])
  let keySecond := ("requestKeySecond", rawApp "ite" [
    rawEq (rawN "request") (rawN "second"), rawN "key", rawN "requestKeySecond"])
  let status value := ("lastStatus", rawInt value)
  [
    ("approve", [sameUsed, status 200, sameApproved, sameApproverFirst, sameApproverSecond,
      sameRows, sameKeyFirst, sameKeySecond, sameTransactionDepth,
      ("effectTrace", rawEffectAppend ["request_read", "employee_read", "transaction_begin",
        "employee_read", "request_read", "transaction_commit"]),
      increment, status 200, addApproved, approveFirst, approveSecond, sameRows, sameKeyFirst,
      sameKeySecond, sameTransactionDepth,
      ("effectTrace", rawEffectAppend ["request_read", "employee_read", "transaction_begin",
        "employee_read", "request_read", "employee_update", "request_update", "audit_insert",
        "transaction_commit"])]),
    ("reject", noChangeBusinessAssignments 422 ["request_read", "employee_read",
      "transaction_begin", "employee_read", "request_read", "audit_insert", "transaction_commit"]),
    ("retryApprove", noChangeBusinessAssignments 200 ["request_read", "employee_read",
      "transaction_begin", "employee_read", "request_read", "transaction_commit"]),
    ("denyApproval", noChangeBusinessAssignments 403 ["request_read", "employee_read"]),
    ("createRequest", [sameUsed, status 200, sameApproved, sameApproverFirst, sameApproverSecond,
      sameRows, sameKeyFirst, sameKeySecond, sameTransactionDepth,
      ("effectTrace", rawEffectAppend ["employee_read", "transaction_begin", "employee_read",
        "request_read", "transaction_commit"]),
      sameUsed, status 201, sameApproved, sameApproverFirst, sameApproverSecond,
      sameTransactionDepth, addRequest, keyFirst, keySecond,
      ("effectTrace", rawEffectAppend ["employee_read", "transaction_begin", "employee_read",
        "request_read", "request_insert", "audit_insert", "transaction_commit"])]),
    ("rejectCreate", noChangeBusinessAssignments 422 ["employee_read", "transaction_begin",
      "employee_read", "request_read", "transaction_commit"]),
    ("seedRequest", [sameUsed, status 201, sameApproved, sameApproverFirst, sameApproverSecond,
      addRequest, keyFirst, keySecond, sameTransactionDepth,
      ("effectTrace", rawEffectAppend ["employee_read", "transaction_begin", "employee_read",
        "request_read", "request_insert", "audit_insert", "transaction_commit"])])
  ]

/-- Partition a flattened, independently specified assignment list according
    to the number of fields of the selected projection on each guard path. -/
def splitExpectedPathAssignments (paths : List (List String))
    (assignments : List (String × RawExpr)) (belongs : String → Bool) :
    List (List (String × RawExpr)) :=
  match paths with
  | [] => []
  | fields :: rest =>
      let count := (fields.filter belongs).length
      assignments.take count ::
        splitExpectedPathAssignments rest (assignments.drop count) belongs

/-- Several guard paths may share one syntactic write branch. This table
    states which flattened expected write group each guard path reaches. -/
def expectedActionPathValueGroups : List (String × List Nat) := [
  ("approve", [0, 1]), ("reject", [0]), ("retryApprove", [0]),
  ("denyApproval", [0]), ("createRequest", [0, 0, 1]),
  ("rejectCreate", [0]), ("seedRequest", [0])
]

def splitExpectedGroupedPathAssignments (paths : List (List String))
    (groups : List Nat) (assignments : List (String × RawExpr))
    (belongs : String → Bool) : Option (List (List (String × RawExpr))) := do
  if paths.length != groups.length then none else pure ()
  let uniqueGroups := groups.eraseDups
  let representativePaths := uniqueGroups.map fun group =>
    match (List.zip groups paths).find? fun entry => entry.1 == group with
    | some (_, fields) => fields
    | none => []
  let representativeValues := splitExpectedPathAssignments representativePaths assignments belongs
  if representativeValues.length != uniqueGroups.length then none else pure ()
  pure <| groups.map fun group =>
    match (List.zip uniqueGroups representativeValues).find? fun entry => entry.1 == group with
    | some (_, values) => values
    | none => []

def expectedActionPathValues? (actionName : String) :
    Option (List (List (String × RawExpr) × List (String × RawExpr))) := do
  let paths ← (expectedActionPathWriteFields.find? fun entry => entry.1 == actionName).map Prod.snd
  let groups ← (expectedActionPathValueGroups.find? fun entry => entry.1 == actionName).map Prod.snd
  let business ← (expectedBusinessAssignments.find? fun entry => entry.1 == actionName).map Prod.snd
  let history ← (expectedHistoryAssignments.find? fun entry => entry.1 == actionName).map Prod.snd
  let businessByPath ← splitExpectedGroupedPathAssignments paths groups business businessStateField
  let historyByPath ← splitExpectedGroupedPathAssignments paths groups history historyStateField
  if businessByPath.length == paths.length && historyByPath.length == paths.length then
    pure (List.zip businessByPath historyByPath)
  else none

def actionPathValuesMatch (root : Json) (actionName : String)
    (expected : List (List (String × RawExpr) × List (String × RawExpr))) : Bool :=
  match actionRawExpression root actionName with
  | none => false
  | some expression =>
      let actual := (rawActionPathAssignments expression).map fun (_, writes) =>
        (writes.filter fun (field, _) => businessStateField field,
          writes.filter fun (field, _) => historyStateField field)
      decide (actual = expected)

def expectedActionPathValues :
    List (String × List (List (String × RawExpr) × List (String × RawExpr))) :=
  expectedActionPathWriteFields.filterMap fun (actionName, _) =>
    (expectedActionPathValues? actionName).map fun values => (actionName, values)

theorem expectedActionPathValues_present_of_source_entry
    (actionName : String) (pathFields : List (List String))
    (pathValues : List (List (String × RawExpr) × List (String × RawExpr)))
    (hFields : (actionName, pathFields) ∈ expectedActionPathWriteFields)
    (hValues : expectedActionPathValues? actionName = some pathValues) :
    (actionName, pathValues) ∈ expectedActionPathValues := by
  unfold expectedActionPathValues
  apply List.mem_filterMap.mpr
  exact ⟨(actionName, pathFields), hFields, by simp [hValues]⟩

theorem expectedApproveActionPathValues_defined :
    ∃ values, expectedActionPathValues? "approve" = some values := by
  exists (expectedActionPathValues? "approve").getD []

theorem expectedRejectActionPathValues_defined :
    ∃ values, expectedActionPathValues? "reject" = some values := by
  exists (expectedActionPathValues? "reject").getD []

theorem expectedRetryApproveActionPathValues_defined :
    ∃ values, expectedActionPathValues? "retryApprove" = some values := by
  exists (expectedActionPathValues? "retryApprove").getD []

theorem expectedDenyApprovalActionPathValues_defined :
    ∃ values, expectedActionPathValues? "denyApproval" = some values := by
  exists (expectedActionPathValues? "denyApproval").getD []

theorem expectedCreateRequestActionPathValues_defined :
    ∃ values, expectedActionPathValues? "createRequest" = some values := by
  exists (expectedActionPathValues? "createRequest").getD []

theorem expectedRejectCreateActionPathValues_defined :
    ∃ values, expectedActionPathValues? "rejectCreate" = some values := by
  exists (expectedActionPathValues? "rejectCreate").getD []

theorem expectedSeedRequestActionPathValues_defined :
    ∃ values, expectedActionPathValues? "seedRequest" = some values := by
  exists (expectedActionPathValues? "seedRequest").getD []

theorem expectedActionPathValues_available
    (actionName : String) (pathFields : List (List String))
    (hFields : (actionName, pathFields) ∈ expectedActionPathWriteFields) :
    ∃ pathValues, (actionName, pathValues) ∈ expectedActionPathValues := by
  simp only [expectedActionPathWriteFields, List.mem_cons, Prod.mk.injEq] at hFields
  rcases hFields with hApprove | hFields
  · rcases hApprove with ⟨rfl, rfl⟩
    obtain ⟨values, hValues⟩ := expectedApproveActionPathValues_defined
    exact ⟨values, expectedActionPathValues_present_of_source_entry
      "approve" [commonActionPathWriteFields, commonActionPathWriteFields] values
      (by simp [expectedActionPathWriteFields]) hValues⟩
  · rcases hFields with hReject | hFields
    · rcases hReject with ⟨rfl, rfl⟩
      obtain ⟨values, hValues⟩ := expectedRejectActionPathValues_defined
      exact ⟨values, expectedActionPathValues_present_of_source_entry
        "reject" [commonActionPathWriteFields] values
        (by simp [expectedActionPathWriteFields]) hValues⟩
    · rcases hFields with hRetry | hFields
      · rcases hRetry with ⟨rfl, rfl⟩
        obtain ⟨values, hValues⟩ := expectedRetryApproveActionPathValues_defined
        exact ⟨values, expectedActionPathValues_present_of_source_entry
          "retryApprove" [commonActionPathWriteFields] values
          (by simp [expectedActionPathWriteFields]) hValues⟩
      · rcases hFields with hDeny | hFields
        · rcases hDeny with ⟨rfl, rfl⟩
          obtain ⟨values, hValues⟩ := expectedDenyApprovalActionPathValues_defined
          exact ⟨values, expectedActionPathValues_present_of_source_entry
            "denyApproval" [commonActionPathWriteFields] values
            (by simp [expectedActionPathWriteFields]) hValues⟩
        · rcases hFields with hCreate | hFields
          · rcases hCreate with ⟨rfl, rfl⟩
            obtain ⟨values, hValues⟩ := expectedCreateRequestActionPathValues_defined
            exact ⟨values, expectedActionPathValues_present_of_source_entry
              "createRequest" [commonActionPathWriteFields, commonActionPathWriteFields,
                createFreshPathWriteFields] values
              (by simp [expectedActionPathWriteFields]) hValues⟩
          · rcases hFields with hRejectCreate | hSeed
            · rcases hRejectCreate with ⟨rfl, rfl⟩
              obtain ⟨values, hValues⟩ := expectedRejectCreateActionPathValues_defined
              exact ⟨values, expectedActionPathValues_present_of_source_entry
                "rejectCreate" [commonActionPathWriteFields] values
                (by simp [expectedActionPathWriteFields]) hValues⟩
            · rcases hSeed with hSeed | hNil
              · rcases hSeed with ⟨rfl, rfl⟩
                obtain ⟨values, hValues⟩ := expectedSeedRequestActionPathValues_defined
                exact ⟨values, expectedActionPathValues_present_of_source_entry
                  "seedRequest" [commonActionPathWriteFields] values
                  (by simp [expectedActionPathWriteFields]) hValues⟩
              · simp at hNil

def leafActionPathValuesRecognized (root : Json) : Bool :=
  expectedActionPathValues.all fun (actionName, expected) =>
    actionPathValuesMatch root actionName expected

theorem leafActionPathValuesRecognized_sound (root : Json)
    (h : leafActionPathValuesRecognized root = true) :
    ∀ actionName expected, (actionName, expected) ∈ expectedActionPathValues →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        ((rawActionPathAssignments expression).map fun (_, writes) =>
          (writes.filter fun (field, _) => businessStateField field,
            writes.filter fun (field, _) => historyStateField field)) = expected := by
  intro actionName expected hEntry
  have hAll := List.all_eq_true.mp h
  have hOne := hAll (actionName, expected) hEntry
  change actionPathValuesMatch root actionName expected = true at hOne
  cases hExpression : actionRawExpression root actionName with
  | none => simp [actionPathValuesMatch, hExpression] at hOne
  | some expression =>
      have hEq : decide
          (((rawActionPathAssignments expression).map fun (_, writes) =>
            (writes.filter fun (field, _) => businessStateField field,
              writes.filter fun (field, _) => historyStateField field)) = expected) = true := by
        simpa [actionPathValuesMatch, hExpression] using hOne
      exact ⟨expression, rfl, of_decide_eq_true hEq⟩

def leafActionExpressionsSupported (root : Json) : Bool :=
  expectedBusinessAssignments.all fun (actionName, _) =>
    actionRawExpressionJsonSupported root actionName &&
      match actionRawExpression root actionName with
      | none => false
      | some expression => rawAssignmentsWellFormed expression

def leafBusinessAssignmentsRecognized (root : Json) : Bool :=
  expectedBusinessAssignments.all fun (actionName, expected) =>
    businessAssignmentsMatch root actionName expected

def leafHistoryAssignmentsRecognized (root : Json) : Bool :=
  expectedHistoryAssignments.all fun (actionName, expected) =>
    historyAssignmentsMatch root actionName expected

def leafAssignmentsUseOnlyModeledState (root : Json) : Bool :=
  expectedBusinessAssignments.all fun (actionName, _) =>
    match actionRawExpression root actionName with
    | none => false
    | some expression => assignmentsUseOnlyModeledState expression

theorem leafActionExpressionsSupported_sound (root : Json)
    (h : leafActionExpressionsSupported root = true) :
    ∀ actionName expected, (actionName, expected) ∈ expectedBusinessAssignments →
      actionRawExpressionJsonSupported root actionName = true := by
  intro actionName expected hEntry
  unfold leafActionExpressionsSupported at h
  have hAction := List.all_eq_true.mp h (actionName, expected) hEntry
  have hPair : actionRawExpressionJsonSupported root actionName = true ∧
      (match actionRawExpression root actionName with
      | none => false
      | some expression => rawAssignmentsWellFormed expression) = true := by
    simpa only [Bool.and_eq_true] using hAction
  exact hPair.1

theorem leafAssignmentsUseOnlyModeledState_sound (root : Json)
    (h : leafAssignmentsUseOnlyModeledState root = true) :
    ∀ actionName expected, (actionName, expected) ∈ expectedBusinessAssignments →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        ∀ field value, (field, value) ∈ rawAssignments expression → modeledStateField field = true := by
  intro actionName expected hEntry
  have hAll := List.all_eq_true.mp h
  have hOne := hAll (actionName, expected) hEntry
  change (match actionRawExpression root actionName with
    | none => false
    | some expression => assignmentsUseOnlyModeledState expression) = true at hOne
  cases hExpression : actionRawExpression root actionName with
  | none => simp [hExpression] at hOne
  | some expression =>
      have hKnown : assignmentsUseOnlyModeledState expression = true := by
        simpa [hExpression] using hOne
      exact ⟨expression, rfl,
        assignmentsUseOnlyModeledState_sound expression hKnown⟩

theorem leafBusinessAssignmentsRecognized_sound (root : Json)
    (h : leafBusinessAssignmentsRecognized root = true) :
    ∀ actionName expected, (actionName, expected) ∈ expectedBusinessAssignments →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        projectBusinessAssignments expression = expected := by
  intro actionName expected hEntry
  have hAll := List.all_eq_true.mp h
  have hOne := hAll (actionName, expected) hEntry
  change businessAssignmentsMatch root actionName expected = true at hOne
  cases hExpression : actionRawExpression root actionName with
  | none => simp [businessAssignmentsMatch, hExpression] at hOne
  | some expression =>
      have hDecision : decide (projectBusinessAssignments expression = expected) = true := by
        simpa [businessAssignmentsMatch, hExpression] using hOne
      exact ⟨expression, rfl, of_decide_eq_true hDecision⟩

theorem leafHistoryAssignmentsRecognized_sound (root : Json)
    (h : leafHistoryAssignmentsRecognized root = true) :
    ∀ actionName expected, (actionName, expected) ∈ expectedHistoryAssignments →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        projectHistoryAssignments expression = expected := by
  intro actionName expected hEntry
  have hAll := List.all_eq_true.mp h
  have hOne := hAll (actionName, expected) hEntry
  change historyAssignmentsMatch root actionName expected = true at hOne
  cases hExpression : actionRawExpression root actionName with
  | none => simp [historyAssignmentsMatch, hExpression] at hOne
  | some expression =>
      have hDecision : decide (projectHistoryAssignments expression = expected) = true := by
        simpa [historyAssignmentsMatch, hExpression] using hOne
      exact ⟨expression, rfl, of_decide_eq_true hDecision⟩

/-- Proof-relevant summary of the independent gates used before the finite
    leaf-action interpreter runs. It records parser support, exact projected
    business/history writes and guards, and the absence of writes outside the
    declared state. -/
structure LeafAstContractEvidence (root : Json) : Prop where
  expressionsSupported : ∀ actionName expected,
    (actionName, expected) ∈ expectedBusinessAssignments →
      actionRawExpressionJsonSupported root actionName = true
  guardsMatch : ∀ actionName guards,
    (actionName, guards) ∈ expectedActionGuards →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        rawActionGuards expression = guards
  guardPathsMatch : ∀ actionName paths,
    (actionName, paths) ∈ expectedActionGuardPaths →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        rawActionGuardPaths expression = paths
  pathWritesMatch : ∀ actionName pathFields,
    (actionName, pathFields) ∈ expectedActionPathWriteFields →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        ((rawActionPathAssignments expression).map fun (_, writes) => writes.map Prod.fst) =
          pathFields
  pathValuesMatch : ∀ actionName pathValues,
    (actionName, pathValues) ∈ expectedActionPathValues →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        ((rawActionPathAssignments expression).map fun (_, writes) =>
          (writes.filter fun (field, _) => businessStateField field,
            writes.filter fun (field, _) => historyStateField field)) = pathValues
  businessWritesMatch : ∀ actionName expected,
    (actionName, expected) ∈ expectedBusinessAssignments →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        projectBusinessAssignments expression = expected
  historyWritesMatch : ∀ actionName expected,
    (actionName, expected) ∈ expectedHistoryAssignments →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        projectHistoryAssignments expression = expected
  writesStayInModel : ∀ actionName expected,
    (actionName, expected) ∈ expectedBusinessAssignments →
      ∃ expression, actionRawExpression root actionName = some expression ∧
        ∀ field value, (field, value) ∈ rawAssignments expression →
          modeledStateField field = true

theorem leafAstContractEvidence_of_recognized (root : Json)
    (hExpressions : leafActionExpressionsSupported root = true)
    (hGuards : leafActionGuardsRecognized root = true)
    (hGuardPaths : leafActionGuardPathsRecognized root = true)
    (hPathWrites : leafActionPathWriteFieldsRecognized root = true)
    (hPathValues : leafActionPathValuesRecognized root = true)
    (hBusiness : leafBusinessAssignmentsRecognized root = true)
    (hHistory : leafHistoryAssignmentsRecognized root = true)
    (hModeled : leafAssignmentsUseOnlyModeledState root = true) :
    LeafAstContractEvidence root := by
  exact {
    expressionsSupported := leafActionExpressionsSupported_sound root hExpressions
    guardsMatch := leafActionGuardsRecognized_sound root hGuards
    guardPathsMatch := leafActionGuardPathsRecognized_sound root hGuardPaths
    pathWritesMatch := leafActionPathWriteFieldsRecognized_sound root hPathWrites
    pathValuesMatch := leafActionPathValuesRecognized_sound root hPathValues
    businessWritesMatch := leafBusinessAssignmentsRecognized_sound root hBusiness
    historyWritesMatch := leafHistoryAssignmentsRecognized_sound root hHistory
    writesStayInModel := leafAssignmentsUseOnlyModeledState_sound root hModeled
  }

/-- Connect an accepted leaf-action path-write contract to the path selected
    by a successful execution, provided the decoded expression has a witness
    in the explicit assignment-list tree grammar. Matching the runtime fuel
    to the decoder's fixed bound makes the runtime path summary identical to
    the summary recorded in `LeafAstContractEvidence`. -/
theorem acceptedLeafAction_tree_execution_path_writes_match
    (root : Json) (evidence : LeafAstContractEvidence root)
    (actionName : String)
    (pathFields : List (List String))
    (hPathFields : (actionName, pathFields) ∈ expectedActionPathWriteFields)
    (expression : RawExpr)
    (hExpression : actionRawExpression root actionName = some expression)
    (tree : RawAssignmentListTree)
    (hTree : tree.toRawExpr = expression)
    (fuel : Nat) (hFixedFuel : fuel + 2 = rawExprDecodeFuelBound)
    (environment : RuntimeEnvironment) (updates : RuntimeUpdates)
    (hHeight : tree.height + 2 < fuel)
    (hRun : evalRawActionCore fuel environment tree.toRawExpr = some updates) :
    ∃ path assignments evalFuel decisions,
      fuel = evalFuel + path.length + 2 ∧
      RuntimeAssignmentsEvaluate evalFuel environment assignments updates ∧
      path = decisions.map rawDecisionGuard ∧
      RawDecisionPathEvaluates environment (fuel - 1) decisions ∧
      assignments.map Prod.fst ∈ pathFields ∧
      (∀ field rhs, (field, rhs) ∈ assignments →
        ∃ value, evalRawTerm evalFuel environment rhs = some value ∧
          runtimeLookup (applyRuntimeUpdates environment updates) field = some value) := by
  obtain ⟨checkedExpression, hCheckedExpression, hExpectedFields⟩ :=
    evidence.pathWritesMatch actionName pathFields hPathFields
  have hSameExpression : checkedExpression = expression := by
    rw [hExpression] at hCheckedExpression
    exact (Option.some.inj hCheckedExpression).symm
  subst checkedExpression
  obtain ⟨path, assignments, evalFuel, decisions, hFuel, hPath, hValues,
    hPathDecisions, hDecisions, hObserved⟩ :=
    rawAssignmentListTree_success_leaf_assignments_observed tree fuel environment
      updates hHeight (by simpa [hTree] using hRun)
  have hPathFixed : (path, assignments) ∈
      rawActionPathAssignments expression := by
    change (path, assignments) ∈
      rawActionPathAssignmentsFuel (fuel + 2) tree.toRawExpr at hPath
    rw [hFixedFuel, hTree] at hPath
    simpa [rawActionPathAssignments] using hPath
  have hFieldPathMember : assignments.map Prod.fst ∈
      (rawActionPathAssignments expression).map fun (_, writes) => writes.map Prod.fst := by
    apply List.mem_map.mpr
    exact ⟨(path, assignments), hPathFixed, rfl⟩
  rw [hExpectedFields] at hFieldPathMember
  exact ⟨path, assignments, evalFuel, decisions, hFuel, hValues,
    hPathDecisions, hDecisions, hFieldPathMember, hObserved⟩

/-- Generated Quint action declarations are lambdas. This variant connects an
    accepted action declaration to the same assignment-list tree grammar by
    representing the lambda body as the tree. It accounts for the lambda's
    one unit of runtime and path-extractor fuel, which the bare-tree theorem
    does not cover. -/
theorem acceptedLeafAction_lambda_tree_execution_path_writes_match
    (root : Json) (evidence : LeafAstContractEvidence root)
    (actionName : String)
    (pathFields : List (List String))
    (hPathFields : (actionName, pathFields) ∈ expectedActionPathWriteFields)
    (expression : RawExpr)
    (hExpression : actionRawExpression root actionName = some expression)
    (parameters : List String)
    (tree : RawAssignmentListTree)
    (hTree : expression = .lambda parameters tree.toRawExpr)
    (fuel : Nat) (hFixedFuel : fuel + 2 = rawExprDecodeFuelBound)
    (environment : RuntimeEnvironment) (updates : RuntimeUpdates)
    (hHeight : tree.height + 2 < fuel - 1)
    (hRun : evalRawActionCore fuel environment expression = some updates) :
    ∃ path assignments evalFuel decisions,
      fuel = evalFuel + path.length + 3 ∧
      RuntimeAssignmentsEvaluate evalFuel environment assignments updates ∧
      path = decisions.map rawDecisionGuard ∧
      RawDecisionPathEvaluates environment (fuel - 2) decisions ∧
      assignments.map Prod.fst ∈ pathFields ∧
      (∀ field rhs, (field, rhs) ∈ assignments →
        ∃ value, evalRawTerm evalFuel environment rhs = some value ∧
          runtimeLookup (applyRuntimeUpdates environment updates) field = some value) := by
  subst expression
  have hFuelPositive : 1 < fuel := by omega
  have hFuelEq : fuel = fuel - 1 + 1 := by omega
  rw [hFuelEq] at hRun
  have hBodyRun : evalRawActionCore (fuel - 1) environment tree.toRawExpr = some updates := by
    simpa [evalRawActionCore] using hRun
  obtain ⟨path, assignments, evalFuel, decisions, hFuel, hPath, hValues,
    hPathDecisions, hDecisions, hObserved⟩ :=
    rawAssignmentListTree_success_leaf_assignments_observed tree (fuel - 1)
      environment updates hHeight hBodyRun
  obtain ⟨checkedExpression, hCheckedExpression, hExpectedFields⟩ :=
    evidence.pathWritesMatch actionName pathFields hPathFields
  have hSameExpression : checkedExpression = .lambda parameters tree.toRawExpr := by
    rw [hExpression] at hCheckedExpression
    exact (Option.some.inj hCheckedExpression).symm
  have hPathFixed : (path, assignments) ∈
      rawActionPathAssignments (.lambda parameters tree.toRawExpr) := by
    change (path, assignments) ∈
      rawActionPathAssignmentsFuel rawExprDecodeFuelBound
        (.lambda parameters tree.toRawExpr)
    have hTreeFuel : (fuel - 1) + 2 = rawExprDecodeFuelBound - 1 := by omega
    simpa [rawActionPathAssignments, rawActionPathAssignmentsFuel,
      rawExprDecodeFuelBound, hTreeFuel] using hPath
  have hExpectedFields' :
      ((rawActionPathAssignments (.lambda parameters tree.toRawExpr)).map
        fun (_, writes) => writes.map Prod.fst) = pathFields := by
    simpa [hSameExpression] using hExpectedFields
  have hFieldPathMember : assignments.map Prod.fst ∈
      (rawActionPathAssignments (.lambda parameters tree.toRawExpr)).map
        fun (_, writes) => writes.map Prod.fst := by
    apply List.mem_map.mpr
    exact ⟨(path, assignments), hPathFixed, rfl⟩
  rw [hExpectedFields'] at hFieldPathMember
  have hFuel' : fuel = evalFuel + path.length + 3 := by omega
  have hDecisions' :
      RawDecisionPathEvaluates environment (fuel - 2) decisions := by
    have hEq : (fuel - 1) - 1 = fuel - 2 := by omega
    simpa [hEq] using hDecisions
  exact ⟨path, assignments, evalFuel, decisions, hFuel', hValues,
    hPathDecisions, hDecisions', hFieldPathMember, hObserved⟩

/-- Connect the accepted AST path-write contract directly to any decoded
    finite action tree, including mixed guard/write sequences. Unlike the
    assignment-list compatibility lemmas above, this theorem needs no separate
    `RawAssignmentListTree` witness: the finite-tree decoder round-trip and
    structural path-summary theorem are sufficient. A successful execution
    therefore selects exactly a contract-approved path and its writes agree
    bidirectionally with the concrete update values. -/
theorem acceptedLeafAction_finiteTree_execution_path_writes_match
    (root : Json) (evidence : LeafAstContractEvidence root)
    (actionName : String)
    (pathFields : List (List String))
    (hPathFields : (actionName, pathFields) ∈ expectedActionPathWriteFields)
    (expression : RawExpr)
    (hExpression : actionRawExpression root actionName = some expression)
    (parameters : List String) (tree : RawFiniteActionTree)
    (hTree : expression = .lambda parameters tree.toRawExpr)
    (fuel : Nat) (hContractHeight : tree.height ≤ rawExprDecodeFuelBound - 2)
    (environment : RuntimeEnvironment) (updates : RuntimeUpdates)
    (hHeight : tree.height + 1 ≤ fuel - 1)
    (hSafe : tree.syntaxSafe = true)
    (hRun : evalRawActionCore fuel environment expression = some updates) :
    ∃ path writes,
      (path, writes) ∈ rawActionPathAssignments expression ∧
      writes.map Prod.fst ∈ pathFields ∧
      RawActionPathGuardsHold environment path ∧
      RawActionWritesEvaluate environment writes updates ∧
      (∀ field rhs, (field, rhs) ∈ writes →
        ∃ value termFuel,
          evalRawTerm termFuel environment rhs = some value ∧
          runtimeLookup (applyRuntimeUpdates environment updates) field = some value) := by
  subst expression
  have hFuelPositive : 1 < fuel := by omega
  have hFuelEq : fuel = fuel - 1 + 1 := by omega
  rw [hFuelEq] at hRun
  have hBodyRun : evalRawActionCore (fuel - 1) environment tree.toRawExpr = some updates := by
    simpa [evalRawActionCore] using hRun
  obtain ⟨path, writes, hRunPath, hGuards, hValues, hObserved⟩ :=
    rawFiniteActionTree_success_path_writes_observed tree (fuel - 1)
      environment updates hHeight hSafe hBodyRun
  have hRuntimePathSummary :
      rawActionPathAssignmentsFuel (fuel - 1) tree.toRawExpr = tree.pathAssignments := by
    have hExact := rawFiniteActionTree_pathAssignments_exact tree (fuel - 2)
      (by omega) hSafe
    have hFuel : fuel - 2 + 1 = fuel - 1 := by omega
    simpa [hFuel] using hExact
  have hSelectedStructural : (path, writes) ∈ tree.pathAssignments := by
    rw [← hRuntimePathSummary]
    exact hRunPath
  have hContractTreeSummary :
      rawActionPathAssignmentsFuel (rawExprDecodeFuelBound - 1) tree.toRawExpr =
        tree.pathAssignments := by
    have hExact := rawFiniteActionTree_pathAssignments_exact tree
      (rawExprDecodeFuelBound - 2) hContractHeight hSafe
    have hFuel : rawExprDecodeFuelBound - 2 + 1 = rawExprDecodeFuelBound - 1 := by
      simp [rawExprDecodeFuelBound]
    simpa [hFuel] using hExact
  have hContractExpressionSummary :
      rawActionPathAssignments (.lambda parameters tree.toRawExpr) = tree.pathAssignments := by
    change rawActionPathAssignmentsFuel (rawExprDecodeFuelBound - 1)
      tree.toRawExpr = tree.pathAssignments
    exact hContractTreeSummary
  have hSelectedContractPath :
      (path, writes) ∈ rawActionPathAssignments (.lambda parameters tree.toRawExpr) := by
    rw [hContractExpressionSummary]
    exact hSelectedStructural
  obtain ⟨checkedExpression, hCheckedExpression, hExpectedFields⟩ :=
    evidence.pathWritesMatch actionName pathFields hPathFields
  have hSameExpression : checkedExpression = .lambda parameters tree.toRawExpr := by
    rw [hExpression] at hCheckedExpression
    exact (Option.some.inj hCheckedExpression).symm
  have hFieldPathMember : writes.map Prod.fst ∈
      (rawActionPathAssignments (.lambda parameters tree.toRawExpr)).map
        fun (_, pathWrites) => pathWrites.map Prod.fst := by
    apply List.mem_map.mpr
    exact ⟨(path, writes), hSelectedContractPath, rfl⟩
  rw [hSameExpression] at hExpectedFields
  rw [hExpectedFields] at hFieldPathMember
  exact ⟨path, writes, hSelectedContractPath, hFieldPathMember,
    hGuards, hValues, hObserved⟩

/-- Strengthen the selected-path result with the exact statically checked
    business/history RHS group for that path. This closes the gap between
    proving only that runtime writes target allowed fields and proving that a
    successful execution follows one of the AST paths whose complete write
    expressions were checked against the finite Rails contract. -/
theorem acceptedLeafAction_finiteTree_execution_selects_contract_path_values
    (root : Json) (evidence : LeafAstContractEvidence root)
    (actionName : String)
    (pathFields : List (List String))
    (hPathFields : (actionName, pathFields) ∈ expectedActionPathWriteFields)
    (pathValues : List (List (String × RawExpr) × List (String × RawExpr)))
    (hPathValues : (actionName, pathValues) ∈ expectedActionPathValues)
    (expression : RawExpr)
    (hExpression : actionRawExpression root actionName = some expression)
    (parameters : List String) (tree : RawFiniteActionTree)
    (hTree : expression = .lambda parameters tree.toRawExpr)
    (fuel : Nat) (hContractHeight : tree.height ≤ rawExprDecodeFuelBound - 2)
    (environment : RuntimeEnvironment) (updates : RuntimeUpdates)
    (hHeight : tree.height + 1 ≤ fuel - 1)
    (hSafe : tree.syntaxSafe = true)
    (hRun : evalRawActionCore fuel environment expression = some updates) :
    ∃ path writes,
      (path, writes) ∈ rawActionPathAssignments expression ∧
      (writes.filter fun (field, _) => businessStateField field,
        writes.filter fun (field, _) => historyStateField field) ∈ pathValues ∧
      RawActionPathGuardsHold environment path ∧
      RawActionWritesEvaluate environment writes updates ∧
      (∀ field rhs, (field, rhs) ∈ writes →
        ∃ value termFuel,
          evalRawTerm termFuel environment rhs = some value ∧
          runtimeLookup (applyRuntimeUpdates environment updates) field = some value) := by
  obtain ⟨path, writes, hSelected, _hFields, hGuards, hValues, hObserved⟩ :=
    acceptedLeafAction_finiteTree_execution_path_writes_match root evidence actionName
      pathFields hPathFields expression hExpression parameters tree hTree fuel
      hContractHeight environment updates hHeight hSafe hRun
  obtain ⟨checkedExpression, hCheckedExpression, hExpectedValues⟩ :=
    evidence.pathValuesMatch actionName pathValues hPathValues
  have hSameExpression : checkedExpression = expression := by
    rw [hExpression] at hCheckedExpression
    exact (Option.some.inj hCheckedExpression).symm
  subst checkedExpression
  have hSelectedProjection :
      (writes.filter fun (field, _) => businessStateField field,
        writes.filter fun (field, _) => historyStateField field) ∈
        (rawActionPathAssignments expression).map fun (_, pathWrites) =>
          (pathWrites.filter fun (field, _) => businessStateField field,
            pathWrites.filter fun (field, _) => historyStateField field) := by
    apply List.mem_map.mpr
    exact ⟨(path, writes), hSelected, rfl⟩
  rw [hExpectedValues] at hSelectedProjection
  exact ⟨path, writes, hSelected, hSelectedProjection, hGuards, hValues, hObserved⟩

theorem evalRawAction_updates_are_modeled (fuel : Nat)
    (environment : RuntimeEnvironment) (expression : RawExpr) (updates : RuntimeUpdates)
    (hEval : evalRawAction fuel environment expression = some updates)
    (hModeled : ∀ field value, (field, value) ∈ rawAssignments expression →
      modeledStateField field = true) :
    ∀ update ∈ updates, modeledStateField update.1 = true := by
  intro update hUpdate
  obtain ⟨value, hAssigned⟩ :=
    evalRawAction_targets_are_assignments fuel environment expression updates hEval update hUpdate
  exact hModeled update.1 value hAssigned

theorem acceptedLeafAction_execution_updates_are_modeled (root : Json)
    (evidence : LeafAstContractEvidence root)
    (actionName : String) (expected : List (String × RawExpr))
    (hAction : (actionName, expected) ∈ expectedBusinessAssignments)
    (expression : RawExpr)
    (hExpression : actionRawExpression root actionName = some expression)
    (fuel : Nat) (environment : RuntimeEnvironment) (updates : RuntimeUpdates)
    (hEval : evalRawAction fuel environment expression = some updates) :
    ∀ update ∈ updates, modeledStateField update.1 = true := by
  obtain ⟨checkedExpression, hCheckedExpression, hModeled⟩ :=
    evidence.writesStayInModel actionName expected hAction
  have hSameExpression : checkedExpression = expression := by
    rw [hExpression] at hCheckedExpression
    exact (Option.some.inj hCheckedExpression).symm
  subst checkedExpression
  exact evalRawAction_updates_are_modeled fuel environment expression updates hEval hModeled

theorem acceptedLeafAction_successful_run_updates_are_modeled (root : Json)
    (evidence : LeafAstContractEvidence root)
    (actionName : String) (expected : List (String × RawExpr))
    (hAction : (actionName, expected) ∈ expectedBusinessAssignments)
    (expression : RawExpr)
    (hExpression : actionRawExpression root actionName = some expression)
    (fuel : Nat) (environment next : RuntimeEnvironment)
    (hRun : runRawAction fuel environment expression = some next) :
    ∃ updates, evalRawAction fuel environment expression = some updates ∧
      ∀ update ∈ updates, modeledStateField update.1 = true := by
  unfold runRawAction at hRun
  cases hUpdates : evalRawAction fuel environment expression with
  | none => simp [hUpdates] at hRun
  | some updates =>
      simp [hUpdates] at hRun
      exact ⟨updates, rfl,
        acceptedLeafAction_execution_updates_are_modeled root evidence actionName expected
          hAction expression hExpression fuel environment updates hUpdates⟩

def leafActionsRecognized (root : Json) : Bool :=
  actionContainsAll root "approve" approveLeafContract &&
  actionContainsAll root "reject" rejectApprovalLeafContract &&
  actionContainsAll root "retryApprove" retryApprovalLeafContract &&
  actionContainsAll root "denyApproval" denyApprovalLeafContract &&
  actionContainsAll root "createRequest" createLeafContract &&
  actionContainsAll root "rejectCreate" rejectCreateLeafContract &&
  actionContainsAll root "seedRequest" seedRequestLeafContract

theorem leafActionsRecognized_sound (root : Json)
    (h : leafActionsRecognized root = true) :
    ((((((actionContainsAll root "approve" approveLeafContract = true ∧
      actionContainsAll root "reject" rejectApprovalLeafContract = true) ∧
      actionContainsAll root "retryApprove" retryApprovalLeafContract = true) ∧
      actionContainsAll root "denyApproval" denyApprovalLeafContract = true) ∧
      actionContainsAll root "createRequest" createLeafContract = true) ∧
      actionContainsAll root "rejectCreate" rejectCreateLeafContract = true) ∧
      actionContainsAll root "seedRequest" seedRequestLeafContract = true) := by
  simp only [leafActionsRecognized, Bool.and_eq_true] at h
  exact h

def n (name : String) : Expr := .name name
def app2 (opcode : String) (first second : Expr) : Expr := .app2 opcode first second
def app3 (opcode : String) (first second third : Expr) : Expr :=
  .app3 opcode first second third
def ite (condition yes no : Expr) : Expr := app3 "ite" condition yes no

def expectedApprovalDispatcher : Expr :=
  .lambda2 "actor" "request" <|
    ite (app2 "eq" (n "actor") (n "peer"))
      (app2 "denyApproval" (n "actor") (n "request"))
      (ite (app2 "in" (n "request") (n "approved"))
        (app2 "retryApprove" (n "actor") (n "request"))
        (ite (app2 "ilte" (app2 "iadd" (n "used") (n "requestDays")) (n "total"))
          (app2 "approve" (n "actor") (n "request"))
          (app2 "reject" (n "actor") (n "request"))))

def expectedCreateDispatcher : Expr :=
  .lambda3 "request" "actor" "key" <|
    ite (app2 "in" (n "request") (n "requestRows"))
      (app3 "createRequest" (n "request") (n "actor") (n "key"))
      (ite (app2 "ilte" (app2 "iadd" (n "used") (n "requestDays")) (n "total"))
        (app3 "createRequest" (n "request") (n "actor") (n "key"))
        (app2 "rejectCreate" (n "request") (n "actor")))

def approvalDispatcherRecognized (root : Json) : Bool :=
  decide (actionExpression root "extractedApprove" = some expectedApprovalDispatcher)

def createDispatcherRecognized (root : Json) : Bool :=
  decide (actionExpression root "extractedCreateRequest" = some expectedCreateDispatcher)

inductive ApprovalBranch where
  | deny
  | retry
  | approve
  | reject
  deriving Repr, DecidableEq

def approvalCondition (expression : Expr) (isPeer alreadyApproved fitsBalance : Bool) :
    Option Bool :=
  match expression with
  | .app2 "eq" (.name "actor") (.name "peer") => some isPeer
  | .app2 "in" (.name "request") (.name "approved") => some alreadyApproved
  | .app2 "ilte" (.app2 "iadd" (.name "used") (.name "requestDays")) (.name "total") =>
      some fitsBalance
  | _ => none

def approvalAction (expression : Expr) : Option ApprovalBranch :=
  match expression with
  | .app2 "denyApproval" (.name "actor") (.name "request") => some .deny
  | .app2 "retryApprove" (.name "actor") (.name "request") => some .retry
  | .app2 "approve" (.name "actor") (.name "request") => some .approve
  | .app2 "reject" (.name "actor") (.name "request") => some .reject
  | _ => none

def evaluateApprovalDispatch (expression : Expr) (isPeer alreadyApproved fitsBalance : Bool) :
    Option ApprovalBranch :=
  match expression with
  | .lambda2 "actor" "request" body =>
      evaluateApprovalDispatch body isPeer alreadyApproved fitsBalance
  | .app3 "ite" condition yes no =>
      match approvalCondition condition isPeer alreadyApproved fitsBalance with
      | some true => evaluateApprovalDispatch yes isPeer alreadyApproved fitsBalance
      | some false => evaluateApprovalDispatch no isPeer alreadyApproved fitsBalance
      | none => none
  | action => approvalAction action

def expectedApprovalBranch (isPeer alreadyApproved fitsBalance : Bool) : ApprovalBranch :=
  if isPeer then .deny
  else if alreadyApproved then .retry
  else if fitsBalance then .approve
  else .reject

theorem expectedApprovalDispatcher_semantics (isPeer alreadyApproved fitsBalance : Bool) :
    evaluateApprovalDispatch expectedApprovalDispatcher isPeer alreadyApproved fitsBalance =
      some (expectedApprovalBranch isPeer alreadyApproved fitsBalance) := by
  cases isPeer <;> cases alreadyApproved <;> cases fitsBalance <;> rfl

theorem approvalDispatcherRecognized_sound (root : Json)
    (h : approvalDispatcherRecognized root = true) :
    actionExpression root "extractedApprove" = some expectedApprovalDispatcher := by
  exact of_decide_eq_true h

theorem createDispatcherRecognized_sound (root : Json)
    (h : createDispatcherRecognized root = true) :
    actionExpression root "extractedCreateRequest" = some expectedCreateDispatcher := by
  exact of_decide_eq_true h

theorem recognizedApprovalDispatcher_semantics (root : Json)
    (h : approvalDispatcherRecognized root = true)
    (isPeer alreadyApproved fitsBalance : Bool) :
    evaluateApprovalDispatch (Option.getD
      (actionExpression root "extractedApprove") expectedApprovalDispatcher)
      isPeer alreadyApproved fitsBalance =
      some (expectedApprovalBranch isPeer alreadyApproved fitsBalance) := by
  rw [approvalDispatcherRecognized_sound root h]
  exact expectedApprovalDispatcher_semantics isPeer alreadyApproved fitsBalance

/-- Interpret the leaf selected by the parsed approval dispatcher as the
    corresponding finite Quint state transition.  The leaf actions themselves
    are checked separately against their exact guards and ordered assignments
    by `leafActionGuardsRecognized` and `leafBusinessAssignmentsRecognized`. -/
def approvalBranchOutcome (branch : ApprovalBranch) (_total requestId : Nat)
    (row : Rails.RequestCreation.RequestRow)
    (state : Rails.ApplicationWorld.State) : Rails.ApplicationWorld.State × Nat :=
  match branch with
  | .deny => (state, 403)
  | .retry => (state, 200)
  | .approve =>
      ({ state with usedDays := state.usedDays + row.requestedDays, approvedRequestIds :=
        state.approvedRequestIds ++ [requestId] }, 200)
  | .reject => (state, 422)

theorem approval_dispatcher_branch_matches_quint_template
    (actorId total requestId : Nat) (state : Rails.ApplicationWorld.State)
    (row : Rails.RequestCreation.RequestRow)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hFound : state.requests.find? (fun candidate => candidate.id == requestId) = some row) :
    approvalBranchOutcome
      (expectedApprovalBranch (actorId == 11)
        (requestId ∈ state.approvedRequestIds)
        (state.usedDays + row.requestedDays ≤ total))
      total requestId row state =
      Rails.QuintCorrespondence.quintApprovalTemplateAction actorId total requestId state := by
  cases hActor with
  | inl hManager =>
      subst actorId
      by_cases hApproved : requestId ∈ state.approvedRequestIds
      · simp [expectedApprovalBranch, approvalBranchOutcome,
          Rails.QuintCorrespondence.quintApprovalTemplateAction, hFound, hApproved]
      · by_cases hFits : state.usedDays + row.requestedDays ≤ total
        · simp [expectedApprovalBranch, approvalBranchOutcome,
            Rails.QuintCorrespondence.quintApprovalTemplateAction, hFound, hApproved, hFits]
        · simp [expectedApprovalBranch, approvalBranchOutcome,
            Rails.QuintCorrespondence.quintApprovalTemplateAction, hFound, hApproved, hFits]
  | inr hPeerActor =>
      subst actorId
      simp [expectedApprovalBranch, approvalBranchOutcome,
        Rails.QuintCorrespondence.quintApprovalTemplateAction, hFound]

def evaluateApprovalDispatchOutcome (expression : Expr) (actorId total requestId : Nat)
    (state : Rails.ApplicationWorld.State) (row : Rails.RequestCreation.RequestRow) :
    Option (Rails.ApplicationWorld.State × Nat) :=
  (evaluateApprovalDispatch expression (actorId == 11)
    (requestId ∈ state.approvedRequestIds)
    (state.usedDays + row.requestedDays ≤ total)).map fun branch =>
      approvalBranchOutcome branch total requestId row state

theorem recognizedApprovalDispatcher_outcome_matches_quint
    (root : Json) (hRecognized : approvalDispatcherRecognized root = true)
    (actorId total requestId : Nat) (state : Rails.ApplicationWorld.State)
    (row : Rails.RequestCreation.RequestRow)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hFound : state.requests.find? (fun candidate => candidate.id == requestId) = some row) :
    evaluateApprovalDispatchOutcome
      (Option.getD (actionExpression root "extractedApprove") expectedApprovalDispatcher)
      actorId total requestId state row =
      some (Rails.QuintCorrespondence.quintApprovalTemplateAction
        actorId total requestId state) := by
  unfold evaluateApprovalDispatchOutcome
  rw [recognizedApprovalDispatcher_semantics root hRecognized
    (actorId == 11) (requestId ∈ state.approvedRequestIds)
    (state.usedDays + row.requestedDays ≤ total)]
  exact congrArg some (approval_dispatcher_branch_matches_quint_template
    actorId total requestId state row hActor hFound)

inductive CreateBranch where
  | create
  | reject
  deriving Repr, DecidableEq

def createCondition (expression : Expr) (hasRequestRow fitsBalance : Bool) : Option Bool :=
  match expression with
  | .app2 "in" (.name "request") (.name "requestRows") => some hasRequestRow
  | .app2 "ilte" (.app2 "iadd" (.name "used") (.name "requestDays")) (.name "total") =>
      some fitsBalance
  | _ => none

def createAction (expression : Expr) : Option CreateBranch :=
  match expression with
  | .app3 "createRequest" (.name "request") (.name "actor") (.name "key") => some .create
  | .app2 "rejectCreate" (.name "request") (.name "actor") => some .reject
  | _ => none

def evaluateCreateDispatch (expression : Expr) (hasRequestRow fitsBalance : Bool) :
    Option CreateBranch :=
  match expression with
  | .lambda3 "request" "actor" "key" body =>
      evaluateCreateDispatch body hasRequestRow fitsBalance
  | .app3 "ite" condition yes no =>
      match createCondition condition hasRequestRow fitsBalance with
      | some true => evaluateCreateDispatch yes hasRequestRow fitsBalance
      | some false => evaluateCreateDispatch no hasRequestRow fitsBalance
      | none => none
  | action => createAction action

def expectedCreateBranch (hasRequestRow fitsBalance : Bool) : CreateBranch :=
  if hasRequestRow then .create else if fitsBalance then .create else .reject

theorem expectedCreateDispatcher_semantics (hasRequestRow fitsBalance : Bool) :
    evaluateCreateDispatch expectedCreateDispatcher hasRequestRow fitsBalance =
      some (expectedCreateBranch hasRequestRow fitsBalance) := by
  cases hasRequestRow <;> cases fitsBalance <;> rfl

theorem recognizedCreateDispatcher_semantics (root : Json)
    (h : createDispatcherRecognized root = true) (hasRequestRow fitsBalance : Bool) :
    evaluateCreateDispatch (Option.getD
      (actionExpression root "extractedCreateRequest") expectedCreateDispatcher)
      hasRequestRow fitsBalance =
      some (expectedCreateBranch hasRequestRow fitsBalance) := by
  rw [createDispatcherRecognized_sound root h]
  exact expectedCreateDispatcher_semantics hasRequestRow fitsBalance

/-- Interpret a create-dispatcher leaf as the finite Quint create transition.
    A fresh over-balance request is rejected by the dispatcher; all other
    admitted cases delegate to the create action (which handles idempotency,
    key conflicts, and row insertion). -/
def createBranchOutcome (branch : CreateBranch) (total requestDays requestId : Nat)
    (key : String) (state : Rails.ApplicationWorld.State) :
    Rails.ApplicationWorld.State × Nat :=
  match branch with
  | .create => Rails.QuintCorrespondence.quintCreateTransition
      Rails.QuintCorrespondence.finiteOwner Rails.QuintCorrespondence.finiteOwner
      total state.usedDays requestDays requestId key state
  | .reject => (state, 422)

theorem create_dispatcher_branch_matches_quint_template
    (total requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State) :
    createBranchOutcome
      (expectedCreateBranch
        (requestId ∈ state.requests.map Rails.RequestCreation.RequestRow.id)
        (state.usedDays + requestDays ≤ total))
      total requestDays requestId key state =
      Rails.QuintCorrespondence.quintCreateTemplateAction total requestDays
        requestId key state := by
  by_cases hRow : requestId ∈ state.requests.map Rails.RequestCreation.RequestRow.id
  · simp [expectedCreateBranch, createBranchOutcome,
      Rails.QuintCorrespondence.quintCreateTemplateAction, hRow]
  · by_cases hFits : state.usedDays + requestDays ≤ total
    · simp [expectedCreateBranch, createBranchOutcome,
        Rails.QuintCorrespondence.quintCreateTemplateAction, hRow, hFits]
    · simp [expectedCreateBranch, createBranchOutcome,
        Rails.QuintCorrespondence.quintCreateTemplateAction, hRow, hFits]

def evaluateCreateDispatchOutcome (expression : Expr) (total requestDays requestId : Nat)
    (key : String) (state : Rails.ApplicationWorld.State) :
    Option (Rails.ApplicationWorld.State × Nat) :=
  (evaluateCreateDispatch expression
    (requestId ∈ state.requests.map Rails.RequestCreation.RequestRow.id)
    (state.usedDays + requestDays ≤ total)).map fun branch =>
      createBranchOutcome branch total requestDays requestId key state

theorem recognizedCreateDispatcher_outcome_matches_quint
    (root : Json) (hRecognized : createDispatcherRecognized root = true)
    (total requestDays requestId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State) :
    evaluateCreateDispatchOutcome
      (Option.getD (actionExpression root "extractedCreateRequest") expectedCreateDispatcher)
      total requestDays requestId key state =
      some (Rails.QuintCorrespondence.quintCreateTemplateAction total requestDays
        requestId key state) := by
  unfold evaluateCreateDispatchOutcome
  rw [recognizedCreateDispatcher_semantics root hRecognized
    (requestId ∈ state.requests.map Rails.RequestCreation.RequestRow.id)
    (state.usedDays + requestDays ≤ total)]
  exact congrArg some (create_dispatcher_branch_matches_quint_template
    total requestDays requestId key state)

end Rails.QuintAst
