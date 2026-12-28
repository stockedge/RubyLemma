import Lean.Data.Json
import LeanRuby.RubyImport.Surface

/-!
# Prism JSON to the Ruby surface syntax

`scripts/parse_ruby.rb` serialises every Prism node it sees; this file is the only place that
decides which Ruby constructs are accepted. Each rejection names the node's `file:line:column` and
says why, so unsupported Ruby is reported instead of approximated.
-/

namespace LeanRuby.RubyImport

open Lean

private structure ParseCtx where
  path : String

private abbrev ParseM := ReaderT ParseCtx (Except String)

private def nodePos (node : Json) : SourcePos :=
  { line := (node.getObjValAs? Nat "line").toOption.getD 0
    column := ((node.getObjValAs? Nat "column").toOption.getD 0) + 1 }

private def failAt {α : Type} (node : Json) (message : String) : ParseM α := do
  throw s!"{(nodePos node).render (← read).path}: {message}"

private def field (node : Json) (key : String) : ParseM Json :=
  match node.getObjVal? key with
  | .ok value => pure value
  | .error _ => failAt node s!"internal error: Prism node has no `{key}` (parse_ruby.rb and ParsePrism.lean disagree)"

/-- `none` for a missing field or JSON `null`. -/
private def optionalField (node : Json) (key : String) : Option Json :=
  match node.getObjVal? key with
  | .ok .null => none
  | .ok value => some value
  | .error _ => none

private def nodeType (node : Json) : ParseM String :=
  match node.getObjValAs? String "type" with
  | .ok type => pure type
  | .error _ => failAt node "internal error: JSON value is not a Prism node"

private def stringField (node : Json) (key : String) : ParseM String := do
  match (← field node key).getStr? with
  | .ok text => pure text
  | .error _ => failAt node s!"internal error: `{key}` is not a string"

private def listField (node : Json) (key : String) : ParseM (List Json) := do
  match optionalField node key with
  | none => pure []
  | some value =>
    match value.getArr? with
    | .ok items => pure items.toList
    | .error _ => failAt node s!"internal error: `{key}` is not a list"

/-- Hints for the constructs people reach for first; every other node type gets the generic
message. -/
private def unsupportedHint : String → String
  | "while_node" | "until_node" | "for_node" =>
    " (loops need a termination argument; write the iteration as a recursive helper in Lean)"
  | "lambda_node" => " (lambdas are not supported; write `{ |x| x.attribute }`)"
  | "block_argument_node" => " (only `&:symbol` block arguments are supported)"
  | "instance_variable_read_node" | "instance_variable_write_node" =>
    " (instance state is not pure; extract the computation into a method over plain arguments)"
  | "begin_node" | "rescue_node" | "rescue_modifier_node" =>
    " (exceptions are not modelled; a method must return a value on every path)"
  | "float_node" => " (Float arithmetic is not exactly modelled by Lean's Float)"
  | "operator_write_node" =>
    " (write `x = x + 1` instead of compound member mutation)"
  | _ => ""

private def unsupported {α : Type} (node : Json) : ParseM α := do
  let type ← nodeType node
  failAt node s!"unsupported Ruby construct `{type}`{unsupportedHint type}"

/-- `a&.b`; `parse_ruby.rb` adds the flag because Prism keeps it outside the node's fields. -/
private def isSafeNavigation (node : Json) : Bool :=
  (node.getObjValAs? Bool "safe_navigation").toOption.getD false

/-- `Name` or `A::B::Name` (optionally with leading `::` when used in expressions or superclasses). -/
private def parseConstantPathFuel (fuel : Nat) (allowLeadingRoot : Bool) (pathNode : Json) : ParseM String := do
  match fuel with
  | 0 => failAt pathNode "constant path nesting depth limit exceeded"
  | fuel' + 1 =>
    match ← nodeType pathNode with
    | "constant_read_node" => stringField pathNode "name"
    | "constant_path_node" =>
      match optionalField pathNode "parent" with
      | none =>
        if allowLeadingRoot then stringField pathNode "name"
        else failAt pathNode "a definition name must not start with `::`"
      | some parent => pure s!"{← parseConstantPathFuel fuel' allowLeadingRoot parent}::{← stringField pathNode "name"}"
    | _ => failAt pathNode "a `module`/`class` name must be a constant such as `Name` or `A::B`"

mutual
  private def parseExprFuel (fuel : Nat) (node : Json) : ParseM RbExpr := do
    match fuel with
    | 0 => failAt node "Ruby AST nesting depth limit exceeded"
    | fuel' + 1 =>
      let pos := nodePos node
      match ← nodeType node with
      | "integer_node" =>
        match (← field node "value").getInt? with
        | .ok value => pure (.int pos value)
        | .error _ => failAt node "internal error: integer literal is not an integer"
      | "true_node" => pure (.bool pos true)
      | "false_node" => pure (.bool pos false)
      | "string_node" => pure (.str pos (← stringField node "unescaped"))
      | "regular_expression_node" => do
        let options ← match (← field node "options").getInt? with
          | .ok value => pure value
          | .error _ => failAt node "internal error: regexp options are not an integer"
        unless options == 0 do failAt node "regexp options (case/encoding modifiers) are not supported"
        pure (.regexp pos (← stringField node "unescaped"))
      | "interpolated_string_node" => do
        let parts ← (← listField node "parts").mapM fun part => do
          let pPos := nodePos part
          match ← nodeType part with
          | "string_node" => pure (.str pPos (← stringField part "unescaped"))
          | "embedded_statements_node" =>
            match optionalField part "statements" with
            | none => pure (.str pPos "")
            | some stmts =>
              match ← parseStatementsFuel fuel' stmts with
              | [] => pure (.str pPos "")
              | [.expr _ inner] => pure (.call pPos (some inner) "to_s" [])
              | _ => failAt part "string interpolation must contain a single expression"
          | _ => unsupported part
        match parts with
        | [] => pure (.str pos "")
        | first :: rest => pure (rest.foldl (fun acc part => .call pos (some acc) "+" [part]) first)
      | "local_variable_read_node" => pure (.var pos (← stringField node "name"))
      | "it_local_variable_read_node" => pure (.var pos "it")
      | "constant_read_node" => pure (.constRef pos (← stringField node "name"))
      | "constant_path_node" => pure (.constRef pos (← parseConstantPathFuel fuel' true node))
      | "self_node" => pure (.constRef pos "self")
      | "symbol_node" => pure (.sym pos (← stringField node "unescaped"))
      | "nil_node" => pure (.nil pos)
      | "range_node" =>
        let some leftNode := optionalField node "left"
          | failAt node "beginless ranges (`..end`) are not supported"
        let some rightNode := optionalField node "right"
          | failAt node "endless ranges (`start..`) are not supported"
        let excludeEnd ← match ← stringField node "operator" with
          | ".." => pure false
          | "..." => pure true
          | op => failAt node s!"unsupported range operator `{op}`"
        pure (.range pos (← parseExprFuel fuel' leftNode) (← parseExprFuel fuel' rightNode) excludeEnd)
      | "case_node" =>
        let clauses ← (← listField node "conditions").mapM fun whenNode => do
          unless (← nodeType whenNode) == "when_node" do unsupported whenNode
          let values ← (← listField whenNode "conditions").mapM (parseExprFuel fuel')
          let body ← parseOptionalBodyFuel fuel' whenNode "statements"
          pure (values, body)
        let elseBody ← parseElseFuel fuel' (optionalField node "else_clause")
        match optionalField node "predicate" with
        | some predicate => pure (.caseWhen pos (← parseExprFuel fuel' predicate) clauses elseBody)
        | none =>
          let orConds (vals : List RbExpr) : RbExpr :=
            match vals with
            | [] => .bool pos false
            | first :: rest => rest.foldl (fun acc c => .or pos acc c) first
          let rec buildPredCase (rem : List (List RbExpr × List RbStmt)) : ParseM RbExpr := do
            match rem with
            | [] => failAt node "`case` without `when` clauses is not supported"
            | [(vals, body)] => pure (.ifE pos (orConds vals) body elseBody)
            | (vals, body) :: rest =>
              let nextExpr ← buildPredCase rest
              pure (.ifE pos (orConds vals) body (some [.expr pos nextExpr]))
          buildPredCase clauses
      | "parentheses_node" =>
        match optionalField node "body" with
        | none => failAt node "empty parentheses evaluate to nil"
        | some body =>
          match ← parseStatementsFuel fuel' body with
          | [.expr _ inner] => pure inner
          | _ => failAt node "parentheses must contain exactly one expression"
      | "and_node" => pure (.and pos (← parseExprFuel fuel' (← field node "left")) (← parseExprFuel fuel' (← field node "right")))
      | "or_node" => pure (.or pos (← parseExprFuel fuel' (← field node "left")) (← parseExprFuel fuel' (← field node "right")))
      | "array_node" =>
        pure (.array pos (← (← listField node "elements").mapM (parseExprFuel fuel')))
      | "call_node" => parseCallFuel fuel' node pos
      | "keyword_hash_node" | "hash_node" =>
        let pairs ← (← listField node "elements").mapM fun element => do
          unless (← nodeType element) == "assoc_node" do unsupported element
          let keyNode ← field element "key"
          unless (← nodeType keyNode) == "symbol_node" do
            failAt keyNode "only `key: value` pairs with a symbol key are supported"
          let valueNode ← field element "value"
          -- `where(id:)` leaves the value out: it reads the variable or method of the same name.
          let valueExpr ← match ← nodeType valueNode with
            | "implicit_node" => parseExprFuel fuel' (← field valueNode "value")
            | _ => parseExprFuel fuel' valueNode
          pure (← stringField keyNode "unescaped", valueExpr)
        pure (.hash pos pairs)
      | "if_node" =>
        let cond ← parseExprFuel fuel' (← field node "predicate")
        let thenBody ← parseOptionalBodyFuel fuel' node "statements"
        let elseBody ← parseSubsequentFuel fuel' node
        pure (.ifE pos cond thenBody elseBody)
      | "unless_node" =>
        let cond ← parseExprFuel fuel' (← field node "predicate")
        let thenBody ← parseOptionalBodyFuel fuel' node "statements"
        let elseBody ← parseElseFuel fuel' (optionalField node "else_clause")
        pure (.ifE pos (.call pos (some cond) "!" []) thenBody elseBody)
      | _ => unsupported node

  private def parseCallFuel (fuel : Nat) (node : Json) (pos : SourcePos) : ParseM RbExpr := do
    match fuel with
    | 0 => failAt node "Ruby AST nesting depth limit exceeded"
    | fuel' + 1 =>
      let name ← stringField node "name"
      let receiver ← match optionalField node "receiver" with
        | none => pure none
        | some receiverNode => pure (some (← parseExprFuel fuel' receiverNode))
      let args ← match optionalField node "arguments" with
        | none => pure []
        | some argumentsNode => do
          (← listField argumentsNode "arguments").mapM (parseExprFuel fuel')
      if let some blockNode := optionalField node "block" then
        let some receiverExpr := receiver
          | failAt node "a block needs a receiver, as in `list.any? { |x| ... }`"
        let safeNav := isSafeNavigation node
        match ← nodeType blockNode with
        | "block_argument_node" =>
          let exprNode ← field blockNode "expression"
          unless (← nodeType exprNode) == "symbol_node" do
            failAt blockNode "only `&:symbol` block arguments are supported"
          let symName ← stringField exprNode "unescaped"
          let symPos := nodePos exprNode
          if safeNav then
            return .safeBlockCall pos receiverExpr name args "__x"
              [.expr symPos (.call symPos (some (.var symPos "__x")) symName [])]
          else
            return .blockCall pos receiverExpr name args "__x"
              [.expr symPos (.call symPos (some (.var symPos "__x")) symName [])]
        | "block_node" =>
          match optionalField blockNode "parameters" with
          | none =>
            if safeNav then
              failAt blockNode "a block needs one named parameter, as in `{ |x| ... }` or `{ it... }`"
            let body ← match optionalField blockNode "body" with
              | none => failAt blockNode "empty block"
              | some bodyNode => parseStatementsFuel fuel' bodyNode
            return .unitBlockCall pos receiverExpr name args body
          | some parameterBlock =>
            let paramName ←
              match ← nodeType parameterBlock with
              | "it_parameters_node" => pure "it"
              | "numbered_parameters_node" =>
                match (← field parameterBlock "maximum").getNat? with
                | .ok 1 => pure "_1"
                | .ok 2 =>
                  unless name == "each_with_index" do
                    failAt blockNode "two numbered parameters are supported only for `each_with_index`"
                  if safeNav then failAt blockNode "safe navigation with numbered `each_with_index` parameters is not supported"
                  let body ← match optionalField blockNode "body" with
                    | none => failAt blockNode "empty block"
                    | some bodyNode => parseStatementsFuel fuel' bodyNode
                  return .indexedBlockCall pos receiverExpr name args "_1" "_2" body
                | _ => failAt blockNode "a block must have at most one numbered parameter (`_1`), except `each_with_index` which allows `_1` and `_2`"
              | _ =>
                let parameters ← match optionalField parameterBlock "parameters" with
                  | none => failAt blockNode "a block needs named parameters, as in `{ |x| ... }`"
                  | some parametersNode => listField parametersNode "requireds"
                if parameters.length == 2 && name == "each_with_index" then
                  if safeNav then failAt blockNode "safe navigation with a two-parameter `each_with_index` block is not supported"
                  let [elementParam, indexParam] := parameters | failAt blockNode "internal error: expected two block parameters"
                  unless (← nodeType elementParam) == "required_parameter_node" do unsupported elementParam
                  unless (← nodeType indexParam) == "required_parameter_node" do unsupported indexParam
                  let elementName ← stringField elementParam "name"
                  let indexName ← stringField indexParam "name"
                  if elementName == indexName then failAt indexParam "`each_with_index` block parameters must have different names"
                  let body ← match optionalField blockNode "body" with
                    | none => failAt blockNode "empty block"
                    | some bodyNode => parseStatementsFuel fuel' bodyNode
                  return .indexedBlockCall pos receiverExpr name args elementName indexName body
                let [parameter] := parameters
                  | failAt blockNode "a block must have exactly one parameter"
                unless (← nodeType parameter) == "required_parameter_node" do unsupported parameter
                stringField parameter "name"
            let body ← match optionalField blockNode "body" with
              | none => failAt blockNode "empty block"
              | some bodyNode => parseStatementsFuel fuel' bodyNode
            if safeNav then
              return .safeBlockCall pos receiverExpr name args paramName body
            else
              return .blockCall pos receiverExpr name args paramName body
        | _ => unsupported blockNode
      if isSafeNavigation node then
        let some receiverExpr := receiver
          | failAt node "internal error: safe navigation without a receiver"
        pure (.safeCall pos receiverExpr name args)
      else
        pure (.call pos receiver name args)

  /-- The `elsif`/`else` chain of an `if_node`. -/
  private def parseSubsequentFuel (fuel : Nat) (node : Json) : ParseM (Option (List RbStmt)) := do
    match fuel with
    | 0 => failAt node "Ruby AST nesting depth limit exceeded"
    | fuel' + 1 =>
      match optionalField node "subsequent" with
      | none => pure none
      | some next =>
        match ← nodeType next with
        | "else_node" => parseElseFuel fuel' (some next)
        | "if_node" => pure (some [.expr (nodePos next) (← parseExprFuel fuel' next)])
        | _ => unsupported next

  private def parseElseFuel (fuel : Nat) (elseNode : Option Json) : ParseM (Option (List RbStmt)) := do
    match fuel with
    | 0 =>
      match elseNode with
      | none => pure none
      | some node => failAt node "Ruby AST nesting depth limit exceeded"
    | fuel' + 1 =>
      match elseNode with
      | none => pure none
      | some node =>
        match optionalField node "statements" with
        | none => failAt node "empty `else` branch evaluates to nil"
        | some statements => pure (some (← parseStatementsFuel fuel' statements))

  private def parseOptionalBodyFuel (fuel : Nat) (node : Json) (key : String) : ParseM (List RbStmt) := do
    match fuel with
    | 0 => failAt node "Ruby AST nesting depth limit exceeded"
    | fuel' + 1 =>
      match optionalField node key with
      | none => failAt node "empty branch evaluates to nil"
      | some statements => parseStatementsFuel fuel' statements

  private def parseStatementsFuel (fuel : Nat) (node : Json) : ParseM (List RbStmt) := do
    match fuel with
    | 0 => failAt node "Ruby AST nesting depth limit exceeded"
    | fuel' + 1 =>
      unless (← nodeType node) == "statements_node" do unsupported node
      (← listField node "body").mapM (parseStatementFuel fuel')

  private def parseStatementFuel (fuel : Nat) (node : Json) : ParseM RbStmt := do
    match fuel with
    | 0 => failAt node "Ruby AST nesting depth limit exceeded"
    | fuel' + 1 =>
      let pos := nodePos node
      match ← nodeType node with
      | "local_variable_write_node" =>
        pure (.assign pos (← stringField node "name") (← parseExprFuel fuel' (← field node "value")))
      | "local_variable_or_write_node" =>
        let name ← stringField node "name"
        pure (.assign pos name (.or pos (.var pos name) (← parseExprFuel fuel' (← field node "value"))))
      | "local_variable_operator_write_node" =>
        let name ← stringField node "name"
        let op ← stringField node "binary_operator"
        unless ["+", "-", "*"].contains op do
          failAt node s!"operator assignment `{op}=` is not supported (only `+=`, `-=`, `*=`, `||=`)"
        pure (.assign pos name (.call pos (some (.var pos name)) op [← parseExprFuel fuel' (← field node "value")]))
      | "return_node" =>
        match optionalField node "arguments" with
        | none => failAt node "`return` without a value returns nil"
        | some argumentsNode =>
          match ← listField argumentsNode "arguments" with
          | [value] => pure (.ret pos (← parseExprFuel fuel' value))
          | _ => failAt node "`return` with several values returns an array"
      | "next_node" =>
        match optionalField node "arguments" with
        | none => pure (.next pos)
        | some argumentsNode =>
          if (← listField argumentsNode "arguments").isEmpty then pure (.next pos)
          else failAt node "`next` with a value is not supported"
      | _ => pure (.expr pos (← parseExprFuel fuel' node))
end

private def parseDef (fuel : Nat) (allowInstance defaultInstance : Bool) (node : Json) : ParseM RbMethod := do
  let pos := nodePos node
  let isInstance ← match optionalField node "receiver" with
    | some receiver =>
      unless (← nodeType receiver) == "self_node" do
        failAt receiver "only `def self.name` is supported"
      pure false
    | none =>
      unless allowInstance do
        failAt node "only `def self.name` is supported in a module (a plain `def` defines an instance method)"
      pure defaultInstance
  let name ← stringField node "name"
  let params ← match optionalField node "parameters" with
    | none => pure []
    | some parametersNode => do
      for key in ["posts"] do
        unless (← listField parametersNode key).isEmpty do
          failAt parametersNode s!"post-rest positional parameters are not supported (found `{key}`)"
      for key in ["rest", "keyword_rest", "block"] do
        if (optionalField parametersNode key).isSome then
          failAt parametersNode s!"rest, keyword-rest, and block parameters are not supported (found `{key}`)"
      let reqPos ← (← listField parametersNode "requireds").mapM fun parameter => do
        unless (← nodeType parameter) == "required_parameter_node" do unsupported parameter
        pure { name := ← stringField parameter "name", pos := nodePos parameter, kind := .requiredPositional : RbParam }
      let optPos ← (← listField parametersNode "optionals").mapM fun parameter => do
        unless (← nodeType parameter) == "optional_parameter_node" do unsupported parameter
        let defaultExpr ← parseExprFuel fuel (← field parameter "value")
        pure { name := ← stringField parameter "name", pos := nodePos parameter,
               kind := .optionalPositional defaultExpr : RbParam }
      let kws ← (← listField parametersNode "keywords").mapM fun parameter => do
        match ← nodeType parameter with
        | "required_keyword_parameter_node" =>
          pure { name := ← stringField parameter "name", pos := nodePos parameter,
                 kind := .requiredKeyword : RbParam }
        | "optional_keyword_parameter_node" =>
          let defaultExpr ← parseExprFuel fuel (← field parameter "value")
          pure { name := ← stringField parameter "name", pos := nodePos parameter,
                 kind := .optionalKeyword defaultExpr : RbParam }
        | _ => unsupported parameter
      pure (reqPos ++ optPos ++ kws)
  let some bodyNode := optionalField node "body"
    | failAt node s!"method `{name}` has an empty body"
  let body ← match ← nodeType bodyNode with
    | "statements_node" => parseStatementsFuel fuel bodyNode
    | _ => unsupported bodyNode
  pure { name, pos, isInstance, sourcePath := (← read).path, params, body }

/-- Accept only an initializer whose complete behavior is assigning each positional argument to
one instance variable. `Klass.new` is lowered to an ADT constructor, so any other initializer
behavior would make that lowering observably different from Ruby. -/
private def parseSimpleInitializer (node : Json) : ParseM RbConstructor := do
  let parameters? ← match optionalField node "parameters" with
    | none => pure (some [])
    | some parametersNode => do
      if !(← listField parametersNode "optionals").isEmpty ||
         !(← listField parametersNode "posts").isEmpty ||
         !(← listField parametersNode "keywords").isEmpty ||
         (optionalField parametersNode "rest").isSome ||
         (optionalField parametersNode "keyword_rest").isSome ||
         (optionalField parametersNode "block").isSome then
        pure none
      else
        let requireds ← listField parametersNode "requireds"
        let valid ← requireds.allM fun parameter => do
          pure ((← nodeType parameter) == "required_parameter_node")
        if !valid then pure none else
          some <$> requireds.mapM (fun parameter => stringField parameter "name")
  let some parameters := parameters? | return .unsupported
  let some bodyNode := optionalField node "body" | return .unsupported
  if (← nodeType bodyNode) != "statements_node" then return .unsupported
  let mut assignments : List (String × String) := []
  for statement in ← listField bodyNode "body" do
    if (← nodeType statement) != "instance_variable_write_node" then return .unsupported
    let fieldName ← stringField statement "name"
    if !fieldName.startsWith "@" then return .unsupported
    let value ← field statement "value"
    if (← nodeType value) != "local_variable_read_node" then return .unsupported
    assignments := assignments ++ [(fieldName, ← stringField value "name")]
  if parameters.length != assignments.length ||
     parameters.eraseDups.length != parameters.length ||
     (assignments.map Prod.fst).eraseDups.length != assignments.length ||
     (assignments.map Prod.snd).eraseDups.length != assignments.length ||
     assignments.any (fun (_, parameter) => !parameters.contains parameter) then
    return .unsupported
  pure (.fieldAssignments parameters assignments)

private def parseAliasRule (member : Json) : ParseM (Option (List (String × String × SourcePos))) := do
  unless (← nodeType member) == "call_node" do return none
  unless (optionalField member "receiver").isNone && (optionalField member "block").isNone do return none
  let name ← stringField member "name"
  unless name == "alias_rule" do return none
  let some argsNode := optionalField member "arguments" | return none
  let argList ← listField argsNode "arguments"
  let some lastArg := argList.getLast? | return none
  unless (← nodeType lastArg) == "keyword_hash_node" do return none
  let pairs ← listField lastArg "elements"
  let mut targetName : Option String := none
  for pair in pairs do
    if (← nodeType pair) == "assoc_node" then
      let keyNode ← field pair "key"
      let valNode ← field pair "value"
      if (← nodeType keyNode) == "symbol_node" && (← stringField keyNode "unescaped") == "to" &&
          (← nodeType valNode) == "symbol_node" then
        targetName := some (← stringField valNode "unescaped")
  let some target := targetName | return none
  let mut aliases : List (String × String × SourcePos) := []
  for arg in argList.dropLast do
    if (← nodeType arg) == "symbol_node" then
      aliases := aliases ++ [(← stringField arg "unescaped", target, nodePos member)]
  pure (if aliases.isEmpty then none else some aliases)

private def isVisibilityCall (member : Json) : ParseM Bool := do
  unless (← nodeType member) == "call_node" do return false
  unless (optionalField member "receiver").isNone && (optionalField member "block").isNone do return false
  let name ← stringField member "name"
  unless ["private", "protected", "public"].contains name do return false
  match optionalField member "arguments" with
  | none => pure true
  | some argsNode => (← listField argsNode "arguments").allM fun arg => do pure ((← nodeType arg) == "symbol_node")

/-- `selected`: the methods to import. A class has many members that are not pure decisions
(associations, scopes, callbacks); only the selected `def`s are parsed, so an unsupported body
elsewhere in the class does not matter. Without a selection (a module) every `def` is imported. -/
private def parseContainerFuel (fuel : Nat) (isClass : Bool) (selectFor : Bool → String → Option (List String))
    (qualifier : String) (node : Json) : ParseM (List RbModule) := do
  match fuel with
  | 0 => failAt node "Ruby container nesting depth limit exceeded"
  | fuel' + 1 =>
    let name ← match optionalField node "constant_path" with
      | some pathNode => pure (qualifier ++ (← parseConstantPathFuel fuel' false pathNode))
      | none => failAt node "internal error: module without a name"
    let selected := selectFor qualifier.isEmpty name
    if isClass && selected.isNone then
      failAt node s!"a class needs --methods {name}:<a,b,...> (or --methods <a,b,...> for a single class): only the listed methods are imported"
    let superclass ← match optionalField node "superclass" with
      | some superNode =>
        match ← nodeType superNode with
        | "constant_read_node" | "constant_path_node" => pure (some (← parseConstantPathFuel fuel' true superNode))
        | _ => pure none
      | none => pure none
    let members ← match optionalField node "body" with
      | none => pure []
      | some bodyNode => do
        unless (← nodeType bodyNode) == "statements_node" do unsupported bodyNode
        listField bodyNode "body"
    let constructor ← if !isClass then pure none else do
      let initializers ← members.filterM fun member => do
        if (← nodeType member) != "def_node" then return false
        pure ((optionalField member "receiver").isNone &&
          (← stringField member "name") == "initialize")
      match initializers with
      | [] => pure (some (if superclass.isNone then RbConstructor.default else RbConstructor.unsupported))
      | [initializer] => pure (some (← parseSimpleInitializer initializer))
      | _ => pure (some .unsupported)
    let mut constants : List (String × Except String RbExpr) := []
    let mut methods : List RbMethod := []
    let mut aliasRules : List (String × String × SourcePos) := []
    let mut unimportedMethods : List String := []
    let mut nestedClasses : List RbModule := []
    let ctx ← read
    let parseConstMember (m : Json) : ParseM (String × Except String RbExpr) := do
      let constName ← stringField m "name"
      let valNode ← field m "value"
      pure (constName, (parseExprFuel fuel' valNode).run ctx)
    for member in members do
      match ← nodeType member with
      -- `class Scope < Scope` or `module Inner ... end` inside a module/policy.
      | "module_node" =>
        if isClass then
          failAt member "nested `module` inside a `class` is not supported"
        else
          let nestedPath ← parseConstantPathFuel fuel' false (← field member "constant_path")
          let nested ← parseContainerFuel fuel' false selectFor (name ++ "::") member
          nestedClasses := nestedClasses ++ nested
          let _ := nestedPath
      | "class_node" =>
        let nestedName := name ++ "::" ++ (← parseConstantPathFuel fuel' false (← field member "constant_path"))
        if (selectFor false nestedName).isSome then
          nestedClasses := nestedClasses ++ (← parseContainerFuel fuel' true selectFor (name ++ "::") member)
      | "constant_write_node" =>
        constants := constants ++ [← parseConstMember member]
      | "singleton_class_node" =>
        if (← nodeType (← field member "expression")) == "self_node" then
          let bodyMembers ← match optionalField member "body" with
            | none => pure []
            | some bodyNode =>
              if (← nodeType bodyNode) == "statements_node" then listField bodyNode "body" else pure []
          for sm in bodyMembers do
            match ← nodeType sm with
            | "def_node" =>
              let methodName ← stringField sm "name"
              if selected.all (·.contains methodName) then
                methods := methods ++ [← parseDef fuel' true false sm]
            | "constant_write_node" =>
              constants := constants ++ [← parseConstMember sm]
            | _ =>
              if !(← isVisibilityCall sm) && !isClass then
                failAt sm s!"unsupported singleton member `{← nodeType sm}`"
        else unless isClass do unsupported member
      | "def_node" =>
        let methodName ← stringField member "name"
        if selected.all (·.contains methodName) then
          methods := methods ++ [← parseDef fuel' isClass isClass member]
        else if (optionalField member "receiver").isNone then
          unimportedMethods := unimportedMethods ++ [methodName]
      | other =>
        if isClass then
          if let some aliases ← parseAliasRule member then
            aliasRules := aliasRules ++ aliases
        else unless (← isVisibilityCall member) do
          failAt member s!"unsupported module member `{other}` (only `def self.name`, `class << self`, constants, and visibility markers are supported)"
    if isClass then
      for (aliasName, targetName, aliasPos) in aliasRules do
        if selected.all (·.contains aliasName) && !methods.any (fun m => m.name == aliasName && m.isInstance) then
          methods := methods ++ [{
            name := aliasName, pos := aliasPos, isInstance := true, sourcePath := ctx.path,
            params := [], body := [.expr aliasPos (.call aliasPos none targetName [])]
          }]
    if let some names := selected then
      for wanted in names do
        unless methods.any (·.name == wanted) do
          failAt node s!"--methods names `{wanted}`, which `{name}` does not define"
    if !isClass && methods.isEmpty && constants.isEmpty && selected.isNone && !nestedClasses.isEmpty then
      pure nestedClasses
    else
      pure ({ name, isClass, superclass, constants, methods, constructor, unimportedMethods } :: nestedClasses)

/-- Bounded-fuel entry point for parsing Prism JSON into `RbModule`s. -/
def parseRubyModuleWithFuel (fuel : Nat) (path : String) (selectFor : Bool → String → Option (List String)) (ast : Json) :
    Except String (List RbModule) :=
  match fuel with
  | 0 => .error s!"{path}: Ruby AST nesting depth limit exceeded"
  | fuel' + 1 =>
    let run : ParseM (List RbModule) := do
      unless (← nodeType ast) == "program_node" do unsupported ast
      match ← listField (← field ast "statements") "body" with
      | [container] =>
        match ← nodeType container with
        | "module_node" => parseContainerFuel fuel' false selectFor "" container
        | "class_node" =>
          parseContainerFuel fuel' true selectFor "" container
        | _ => failAt container "the file must contain exactly one `module Name ... end` or `class Name ... end`"
      | _ => failAt ast "the file must contain exactly one `module Name ... end` or `class Name ... end`"
    run.run { path }

/-- The program must be exactly one `module Name ... end` or `class Name ... end`; the result is that
container followed by the nested classes selected with `--methods Outer::Inner:name`. -/
def parseRubyModule (path : String) (selectFor : Bool → String → Option (List String)) (ast : Json) :
    Except String (List RbModule) :=
  parseRubyModuleWithFuel 4096 path selectFor ast

end LeanRuby.RubyImport
