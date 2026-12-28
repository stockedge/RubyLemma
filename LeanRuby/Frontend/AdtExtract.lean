import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import LeanRuby.CoreToRuby.Core
import LeanRuby.Frontend.Naming
import LeanRuby.Frontend.TypeLower

/-!
Extraction of `structure` / `inductive` shapes (`AdtInfo`) for the Core program.

Field types are converted through LCNF's mono-phase rule (a structure with exactly one relevant
field is replaced by that field), so ADT guards and lowered function bodies agree on the runtime
representation. `Fin` / `Subtype` boundaries are rejected because that collapse would drop their
invariant.
-/

namespace LeanRuby.Frontend

open Lean
open Lean.Compiler.LCNF
open LeanRuby.CoreToRuby

/-- LCNF's notion of a computationally irrelevant constructor field. -/
private inductive FieldRelevance where
  | runtime
  | proof
  | typeLevel
  deriving BEq

private structure CtorField where
  userName : Name
  type : Lean.Expr
  relevance : FieldRelevance

private def ctorFields (ctorVal : ConstructorVal) : MetaM (Array CtorField) :=
  Meta.forallTelescopeReducing ctorVal.type fun xs _ => do
    let mut fields : Array CtorField := #[]
    for fieldVar in xs.extract ctorVal.numParams xs.size do
      let localDecl ← fieldVar.fvarId!.getDecl
      let isProof ← Meta.isProp localDecl.type
      let isTypeLevel ← Meta.isTypeFormerType localDecl.type
      let relevance :=
        if isProof then FieldRelevance.proof
        else if isTypeLevel then FieldRelevance.typeLevel
        else FieldRelevance.runtime
      fields := fields.push { userName := localDecl.userName, type := localDecl.type, relevance }
    return fields

private def getCtorInfo (env : Environment) (ctorName : Name) : MetaM ConstructorVal := do
  let some (.ctorInfo ctorVal) := env.find? ctorName
    | throwError s!"missing constructor `{ctorName}`"
  return ctorVal

def ctorRuntimeFieldCount (env : Environment) (ctorName : Name) : MetaM Nat := do
  let fields ← ctorFields (← getCtorInfo env ctorName)
  return (fields.filter (·.relevance == .runtime)).size

/-- Converts a raw LCNF projection index into an index over runtime fields only. -/
def remapStructProjIdx (env : Environment) (structName : Name) (rawIdx : Nat) : MetaM Nat := do
  -- Why: `Expr.proj` indices count every constructor field, but the Ruby `Data` classes (and the
  -- Core `ctor` values) hold only runtime-relevant fields, so proofs and type-level fields before
  -- the projected one must not be counted.
  let some (.inductInfo indVal) := env.find? structName
    | return rawIdx
  let some ctorName := indVal.ctors[0]?
    | return rawIdx
  let fields ← ctorFields (← getCtorInfo env ctorName)
  return ((fields.extract 0 rawIdx).filter (·.relevance == .runtime)).size

/-- Types whose Lean value carries a range/predicate that LCNF mono erases by collapsing them to the bare value. -/
private def invariantErasingTypeNames : List Name := [``Fin, ``Subtype]

/--
Unfolds `abbrev` / `def` type aliases (`abbrev Idx := Fin 5`) at the head and inside the type
arguments of `List` / `Option` / `Prod`. LCNF expands aliases before the mono phase, so without this
the boundary check would miss a `Fin` hidden behind an alias.
-/
private def expandTypeAliases (ty : Lean.Expr) (maxDepth : Nat := 1024) : MetaM Lean.Expr := do
  match maxDepth with
  | 0 => throwError "type alias expansion depth limit exceeded"
  | depth + 1 =>
    let expanded ← Meta.whnf ty
    let .const typeName _ := expanded.getAppFn | return expanded
    if isBuiltinAdtName typeName then
      return mkAppN expanded.getAppFn (← expanded.getAppArgs.mapM (expandTypeAliases · depth))
    return expanded

/-- Single-line rendering so boundary errors stay greppable. -/
private def typeText (ty : Lean.Expr) : MetaM String :=
  return (← Meta.ppExpr ty).pretty 10000

/--
Walks a boundary-visible type (exported parameter or ADT field) and rejects types whose proof-level
invariant would vanish. Returns the structures that are collapsed by LCNF mono although they
carry `Prop` fields, so the report can state that those invariants are not enforced in Ruby.
-/
private def inspectBoundaryType (site : String) (rawType : Lean.Expr) (maxDepth : Nat := 1024) :
    MetaM (Array Name) := do
  match maxDepth with
  | 0 => throwError "{site}: boundary type inspection depth limit exceeded"
  | depth + 1 =>
    let ty ← expandTypeAliases rawType
    let .const typeName _ := ty.getAppFn | return #[]
    if invariantErasingTypeNames.contains typeName then
      throwError "{site}: `{(← typeText ty)}` is not supported. LCNF mono represents `{typeName}` as its bare underlying value, so its range/predicate invariant would not be enforced by the Ruby boundary guards. Use a plain type and validate explicitly."
    if isBuiltinAdtName typeName then
      let mut found : Array Name := #[]
      for arg in ty.getAppArgs do
        found := found ++ (← inspectBoundaryType site arg depth)
      return found
    let some trivial ← hasTrivialStructure? typeName | return #[]
    let ctorVal ← getCtorInfo (← getEnv) trivial.ctorName
    let fieldTypeArgs := ty.getAppArgs
    if fieldTypeArgs.size != trivial.numParams then
      throwError "{site}: unexpected type arguments in `{(← typeText ty)}`"
    let fields ← ctorFields ctorVal
    let ctorInstance ← Meta.instantiateForall ctorVal.type fieldTypeArgs
    let wrappedType ← Meta.forallTelescopeReducing ctorInstance fun xs _ => do
      let some x := xs[trivial.fieldIdx]? | throwError "{site}: malformed structure `{typeName}`"
      Meta.inferType x
    let carriesProps := fields.any (·.relevance == .proof)
    let inner ← inspectBoundaryType site wrappedType depth
    return if carriesProps then inner.push typeName else inner

/-- Rejects exported signatures that would lose a `Fin` / `Subtype` invariant at the Ruby boundary. -/
def inspectExportedSignature (declName : Name) : MetaM (Array Name) := do
  let declInfo ← getConstInfo declName
  Meta.forallTelescopeReducing declInfo.type fun xs _ => do
    let mut found : Array Name := #[]
    for x in xs do
      let ty ← Meta.inferType x
      if (← Meta.isProp ty) || (← Meta.isTypeFormerType ty) then
        continue
      let site := s!"parameter `{← x.fvarId!.getUserName}` of `{declName}`"
      found := found ++ (← inspectBoundaryType site ty)
    return found

/--
Extracts the ADT shape of `indName` together with the types whose `Prop` invariants the Ruby
boundary cannot enforce.

Why mono types: bodies are lowered from LCNF mono, where a structure with exactly one
relevant field is replaced by that field. Field types must be converted the same way, otherwise
the guards demand a wrapper object while the body operates on the unwrapped value.
-/
def extractAdtInfo (env : Environment) (indName : Name) : MetaM (AdtInfo × Array Name) := do
  let some (.inductInfo indVal) := env.find? indName
    | throwError s!"expected inductive type `{indName}`"
  let boundaryFieldTy (fieldName : Name) (fieldType : Lean.Expr) : MetaM (Ty × Array Name) := do
    let site := s!"field `{fieldName}` of `{indName}`"
    let collapsed ← inspectBoundaryType site fieldType
    let monoType ← toMonoType (← expandTypeAliases fieldType)
    if monoType.isConstOf ``lcAny then
      throwError "{site}: type `{(← typeText fieldType)}` is polymorphic or dependent, which the verified Ruby subset cannot represent"
    match lowerTyChecked env monoType with
    | .ok ty => return (ty, collapsed)
    | .error msg => throwError "in `{indName}`: {msg}"
  let structInfo? := getStructureInfo? env indName
  let mut ctors : Array CoreToRuby.CtorInfo := #[]
  let mut propWrappers : Array Name := #[]
  for ctorName in indVal.ctors do
    let allFields ← ctorFields (← getCtorInfo env ctorName)
    if allFields.any (·.relevance == .proof) then
      propWrappers := propWrappers.push indName
    let mut fields : Array CoreToRuby.FieldInfo := #[]
    let mut usedFieldNames : Std.HashSet String := {}
    for h : rawIdx in [:allFields.size] do
      let field := allFields[rawIdx]
      if field.relevance != .runtime then
        continue
      let rawName :=
        (structInfo?.bind (·.fieldNames[rawIdx]?)).getD field.userName
      let baseName :=
        if isAnonymousOrHygienic rawName then s!"field_{fields.size}"
        else cleanIdentBase rawName
      let fieldName := freshNameIn usedFieldNames baseName
      usedFieldNames := usedFieldNames.insert fieldName
      let (fieldTy, collapsed) ← boundaryFieldTy rawName field.type
      propWrappers := propWrappers ++ collapsed
      fields := fields.push ⟨fieldName, fieldTy⟩
    ctors := ctors.push ⟨ctorName.toString, fields.toList⟩
  return ({ name := indName.toString, isStruct := structInfo?.isSome, ctors := ctors.toList },
    propWrappers)

def collectAdtsFromTy (acc : OrderedNameSet) : Ty → OrderedNameSet
  | .adt nm => acc.insert nm.toName
  | .list elem => collectAdtsFromTy acc elem
  | .option elem => collectAdtsFromTy acc elem
  | .prod a b => collectAdtsFromTy (collectAdtsFromTy acc a) b
  | _ => acc

end LeanRuby.Frontend
