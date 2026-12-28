import Lean.Data.Json
import LeanRuby.RubyImport.Surface

/-!
# The RBS file as an environment

RBS gives what Ruby lacks: types. `parse_ruby.rb` serialises every `module`, `class` and `type`
alias; this file turns them into enums, records and method signatures.

A class in the RBS is a *record*: its zero-argument methods and `attr_reader`s are the facts a
decision is made from (`desk.blocked?`, `loan.patron_id`). Their values come from the database, an API
or a feature flag, and the importer deliberately does not look inside: they are inputs, and the
theorems are about what the decision does with them. Signatures that use unsupported types are kept
as errors and reported only if something imported touches them, so a big class with a few
unsupported members can still be used.
-/

namespace LeanRuby.RubyImport

open Lean

structure RbEnum where
  /-- The RBS alias name, e.g. `role`. -/
  aliasName : String
  /-- Symbol names in declaration order, e.g. `admin`, `operator`. -/
  constructors : List String
  deriving Repr

structure RbsSignature where
  requiredPositionals : List RbType
  optionalPositionals : List RbType := []
  requiredKeywords : List (String × RbType) := []
  optionalKeywords : List (String × RbType) := []
  returnType : RbType
  deriving Repr

structure RbsMethod where
  name : String
  isSingleton : Bool
  /-- The parameter types and return type, or why the signature is unsupported. -/
  signature : Except String RbsSignature

structure RbsAttr where
  name : String
  type : Except String RbType

structure RbsContainer where
  name : String
  isClass : Bool
  methods : List RbsMethod
  attrs : List RbsAttr

structure RbsEnv where
  enums : List RbEnum := []
  containers : List RbsContainer := []

def RbsEnv.findEnum? (env : RbsEnv) (aliasName : String) : Option RbEnum :=
  env.enums.find? (·.aliasName == aliasName)

def RbsEnv.findContainer? (env : RbsEnv) (name : String) : Option RbsContainer :=
  env.containers.find? (·.name == name)

def RbsEnv.findClass? (env : RbsEnv) (name : String) : Option RbsContainer :=
  env.containers.find? fun c => c.name == name && c.isClass

/-- `user_role` to `UserRole`: the Lean type name of an enum alias. -/
def camelCase (snake : String) : String :=
  "".intercalate ((snake.splitOn "_").map String.capitalize)

private def symbolUnion? (typeJson : Json) : Option (List String) :=
  let symbolOf (member : Json) : Option String :=
    match member.getObjValAs? String "k", member.getObjValAs? String "symbol" with
    | .ok "literal", .ok name => some name
    | _, _ => none
  match typeJson.getObjValAs? String "k" with
  | .ok "union" =>
    match typeJson.getObjValAs? (Array Json) "types" with
    | .ok members => members.toList.mapM symbolOf
    | .error _ => none
  | .ok "literal" => (symbolOf typeJson).map ([·])
  | _ => none

/-- Resolves a serialised RBS type. `aliases`: non-enum aliases, expanded in place (`depth` stops a
cycle, `fuel` bounds total recursion). -/
def convertTypeFuel (fuel : Nat) (path : String) (enums : List RbEnum) (classNames : List String)
    (aliases : List (String × Json)) (depth : Nat) (typeJson : Json) : Except String RbType := do
  match fuel with
  | 0 => throw s!"{path}: RBS type nesting depth limit exceeded"
  | fuel' + 1 =>
    if depth > 8 then throw s!"{path}: type aliases nest too deeply (a cycle?)"
    let kind ← typeJson.getObjValAs? String "k"
    match kind with
    | "bool" => pure .bool
    | "instance" =>
      let name ← typeJson.getObjValAs? String "name"
      let args ← typeJson.getObjValAs? (Array Json) "args"
      if name == "Array" then
        let [element] := args.toList
          | throw s!"{path}: `Array` needs one type argument"
        let inner ← convertTypeFuel fuel' path enums classNames aliases depth element
        match inner with
        | .list _ => throw s!"{path}: nested arrays are not supported"
        | _ => return .list inner
      unless args.isEmpty do
        throw s!"{path}: unsupported RBS type `{name}[...]` (only `Array[T]` is generic)"
      if name == "Integer" then pure .integer
      else if name == "String" then pure .string
      else if classNames.contains name then pure (.named name)
      else if name == "Date" then pure (.named "Date")
      else throw s!"{path}: unsupported RBS type `{name}` (supported: Integer, bool, String, Date, enums, classes of this RBS file, `Array[T]` and `T?`)"
    | "alias" =>
      let name ← typeJson.getObjValAs? String "name"
      if enums.any (·.aliasName == name) then pure (.named name)
      else match aliases.lookup name with
        | some target => convertTypeFuel fuel' path enums classNames aliases (depth + 1) target
        | none => throw s!"{path}: unknown RBS type alias `{name}`"
    | "optional" =>
      let inner ← convertTypeFuel fuel' path enums classNames aliases depth (← typeJson.getObjVal? "inner")
      match inner with
      | .option _ => throw s!"{path}: nested optional types are not supported"
      | _ => pure (.option inner)
    | _ =>
      let text := (typeJson.getObjValAs? String "text").toOption.getD kind
      throw s!"{path}: unsupported RBS type `{text}` (supported: Integer, bool, String, Date, enums, classes of this RBS file, `Array[T]` and `T?`)"

private def convertReturnType (_path : String) (convert : Json → Except String RbType) (typeJson : Json) :
    Except String RbType :=
  match typeJson.getObjValAs? String "k" with
  | .ok "void" => pure .void
  | _ => convert typeJson

private def convertMethod (path : String) (convert : Json → Except String RbType) (methodJson : Json) :
    Except String RbsMethod := do
  let name ← methodJson.getObjValAs? String "name"
  let kind ← methodJson.getObjValAs? String "kind"
  let overloads ← methodJson.getObjValAs? (Array Json) "overloads"
  let signature : Except String RbsSignature := do
    let [overload] := overloads.toList
      | throw s!"{path}: `{name}` must have exactly one signature (found {overloads.size})"
    if let .ok message := overload.getObjValAs? String "unsupported" then
      throw s!"{path}: `{name}`: {message}"
    for (flag, what) in [("has_rest_positional", "a rest parameter"),
        ("has_trailing_positionals", "trailing parameters"),
        ("has_rest_keywords", "rest keyword parameters"), ("has_block", "a block")] do
      if (overload.getObjValAs? Bool flag).toOption.getD false then
        throw s!"{path}: `{name}` uses {what}, which is not supported"
    let required ← overload.getObjValAs? (Array Json) "required"
    let optionalJson := (overload.getObjValAs? (Array Json) "optional").toOption.getD #[]
    let reqKwJson := (overload.getObjValAs? (Array Json) "required_keywords").toOption.getD #[]
    let optKwJson := (overload.getObjValAs? (Array Json) "optional_keywords").toOption.getD #[]
    let parseKwEntry (j : Json) : Except String (String × RbType) := do
      pure (← j.getObjValAs? String "name", ← convert (← j.getObjVal? "type"))
    pure {
      requiredPositionals := ← required.toList.mapM convert
      optionalPositionals := ← optionalJson.toList.mapM convert
      requiredKeywords := ← reqKwJson.toList.mapM parseKwEntry
      optionalKeywords := ← optKwJson.toList.mapM parseKwEntry
      returnType := ← convertReturnType path convert (← overload.getObjVal? "return")
    }
  pure { name, isSingleton := kind == "singleton", signature }

def parseRbsEnv (path : String) (declarations : Json) : Except String RbsEnv := do
  let decls := (← declarations.getArr?).toList
  let kindOf (d : Json) := (d.getObjValAs? String "kind").toOption.getD ""
  let nameOf (d : Json) := (d.getObjValAs? String "name").toOption.getD ""
  let aliasDecls := decls.filter (kindOf · == "alias")
  let enums := aliasDecls.filterMap fun d =>
    ((d.getObjVal? "type").toOption.bind symbolUnion?).map fun symbols =>
      { aliasName := nameOf d, constructors := symbols : RbEnum }
  let otherAliases := aliasDecls.filterMap fun d =>
    if enums.any (·.aliasName == nameOf d) then none else (d.getObjVal? "type").toOption.map (nameOf d, ·)
  let containerDecls := decls.filter fun d => kindOf d == "module" || kindOf d == "class"
  let classNames := (containerDecls.filter (kindOf · == "class")).map nameOf
  let convert := convertTypeFuel 4096 path enums classNames otherAliases 0
  let containers ← containerDecls.mapM fun d => do
    let methods ← (← d.getObjValAs? (Array Json) "methods").toList.mapM (convertMethod path convert)
    let attrs ← (← d.getObjValAs? (Array Json) "attrs").toList.mapM fun a => do
      pure { name := ← a.getObjValAs? String "name", type := convert (← a.getObjVal? "type") : RbsAttr }
    pure { name := nameOf d, isClass := kindOf d == "class", methods, attrs : RbsContainer }
  pure { enums, containers }

end LeanRuby.RubyImport
