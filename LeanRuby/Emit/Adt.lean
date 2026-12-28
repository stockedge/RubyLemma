import LeanRuby.Emit.Naming

/-! # ADT definitions and input guards

Prints Lean `structure`/`inductive` types as `Data.define` constants and builds the per-type
`_guard_<name>!` methods that canonicalise values crossing the Ruby boundary (`printTypeGuard`).
`buildAdtTables` assigns each ADT, constructor and guard a unique Ruby name.

ADTs that can contain themselves (`recursiveAdtNames`) get a depth-bounded Ruby-recursive guard plus a
`GUARD_SCHEMA` entry for the explicit-stack fallback in `lean_runtime.rb`; see `printAdtGuard`. -/

namespace LeanRuby.Emit

open LeanRuby.CoreToRuby

def buildAdtTables (adts : List AdtInfo) :
    (Prod (Std.HashMap String String) (Prod (Std.HashMap String String) (Std.HashMap String String))) :=
  let init : (Prod (Std.HashMap String String) (Prod (Std.HashSet String) (Prod (Std.HashMap String String) (Prod (Std.HashMap String String) (Std.HashSet String))))) :=
    ({}, reservedRubyConsts, {}, {}, {})
  let state := adts.foldl (init := init) fun (cMap, usedC, ctorMap, gMap, usedG) adt =>
    if adt.name == "Prod" then
      (cMap, usedC, ctorMap, gMap, usedG)
    else
      let shortC := toConstPart (shortLeanName adt.name)
      let fullC := toConstPart (String.intercalate "_" (adt.name.splitOn "."))
      let adtConst :=
        if !usedC.contains shortC then shortC
        else freshName usedC fullC
      let usedC' := usedC.insert adtConst
      let ctorMap' :=
        if adt.isStruct then
          match adt.ctors[0]? with
          | some c => ctorMap.insert c.name adtConst
          | none => ctorMap
        else
          let (mC, _) := adt.ctors.foldl (init := (ctorMap, ({} : Std.HashSet String))) fun (cm, usedNested) c =>
            let cBase := toConstPart (shortLeanName c.name)
            let cSafe := if reservedRubyConsts.contains cBase then s!"C{cBase}" else cBase
            let cConst := freshName usedNested cSafe
            (cm.insert c.name s!"{adtConst}::{cConst}", usedNested.insert cConst)
          mC
      let gBase := s!"_guard_{toSnakeCase (shortLeanName adt.name)}!"
      let gFull := s!"_guard_{toSnakeCase (String.intercalate "_" (adt.name.splitOn "."))}!"
      let guardName :=
        if !usedG.contains gBase then gBase
        else
          -- Ruby only allows `!` as the last character of a method name, so the numeric suffix of a
          -- collision goes before it (`_guard_foo_bar_2!`), unlike `freshName`.
          let stem := gFull.dropEnd 1 |>.toString
          (((List.range (usedG.size + 1)).map fun k => s!"{stem}_{k + 2}!").find? (fun cand => !usedG.contains cand)).getD gFull
      (cMap.insert adt.name adtConst, usedC', ctorMap', gMap.insert adt.name guardName, usedG.insert guardName)
  (state.1, state.2.2.1, state.2.2.2.1)

def printAdtDef (adtConsts : Std.HashMap String String) (ctorConsts : Std.HashMap String String)
    (adt : AdtInfo) : String :=
  if adt.name == "Prod" then
    ""
  else
    let adtConst := adtConsts.getD adt.name (toConstPart (shortLeanName adt.name))
    if adt.isStruct then
      let fields := (adt.ctors[0]?).map (fun c => c.fields) |>.getD []
      if fields.isEmpty then
        s!"{adtConst} = Data.define"
      else
        let syms := (memberNames fields).map (fun n => s!":{n}")
        s!"{adtConst} = Data.define({String.intercalate ", " syms})"
    else
      let ctorLines := adt.ctors.map fun c =>
        let fullC := ctorConsts.getD c.name s!"{adtConst}::{toConstPart (shortLeanName c.name)}"
        let cConst := shortLeanName (String.intercalate "." (fullC.splitOn "::"))
        if c.fields.isEmpty then
          s!"  {cConst} = Data.define"
        else
          let syms := (memberNames c.fields).map (fun n => s!":{n}")
          s!"  {cConst} = Data.define({String.intercalate ", " syms})"
      s!"module {adtConst}\n{String.intercalate "\n" ctorLines}\nend"

/-- Ruby expression that checks and canonicalises `valExpr` as `ty`, or none when no check is needed.
`boundedAdts` are the recursive ADTs, whose guard inside another bounded guard is the `depth`-counting
`_bounded_guard_*!` (see `printAdtGuard`); everywhere else they are called through their entry guard. -/
def printTypeGuard (adtGuards : Std.HashMap String String) (valExpr labelInterp : String)
    (ty : Ty) (depth : Nat := 0) (boundedAdts : Std.HashSet String := {}) : Option String :=
  let labelExpr := s!"\"{labelInterp}\""
  match ty with
  | .nat => some s!"LeanRuntime.nat!({valExpr}, {labelExpr})"
  | .int => some s!"LeanRuntime.int!({valExpr}, {labelExpr})"
  | .bool => some s!"LeanRuntime.bool!({valExpr}, {labelExpr})"
  | .string => some s!"LeanRuntime.str!({valExpr}, {labelExpr})"
  | .list elem =>
    let vVar := s!"v_{depth}"
    let iVar := s!"i_{depth}"
    match printTypeGuard adtGuards vVar s!"{labelInterp}[#\{{iVar}}]" elem (depth + 1) boundedAdts with
    | some inner =>
      some s!"LeanRuntime.array!({valExpr}, {labelExpr}).each_with_index.map \{ |{vVar}, {iVar}| {inner} }.freeze"
    | none =>
      some s!"LeanRuntime.array!({valExpr}, {labelExpr}).freeze"
  | .option elem =>
    let oVar := s!"o_{depth}"
    match printTypeGuard adtGuards s!"LeanRuntime::DATA_DECONSTRUCT.bind_call({oVar})[0]" s!"{labelInterp}.value" elem (depth + 1) boundedAdts with
    | some inner =>
      some s!"LeanRuntime.option!({valExpr}, {labelExpr}).then \{ |{oVar}| LeanRuntime::INSTANCE_OF.bind_call({oVar}, LeanRuntime::Option::Some) ? LeanRuntime::Option::Some.new(value: {inner}) : {oVar} }"
    | none =>
      some s!"LeanRuntime.option!({valExpr}, {labelExpr})"
  | .prod fstTy sndTy =>
    let aVar := s!"pa_{depth}"
    let bVar := s!"pb_{depth}"
    let ga := printTypeGuard adtGuards aVar s!"{labelInterp}.fst" fstTy (depth + 1) boundedAdts
    let gb := printTypeGuard adtGuards bVar s!"{labelInterp}.snd" sndTy (depth + 1) boundedAdts
    match ga, gb with
    | some ca, some cb =>
      some s!"LeanRuntime.prod!({valExpr}, {labelExpr}) \{ |{aVar}, {bVar}| [{ca}, {cb}] }"
    | some ca, none =>
      some s!"LeanRuntime.prod!({valExpr}, {labelExpr}) \{ |{aVar}, {bVar}| [{ca}, {bVar}] }"
    | none, some cb =>
      some s!"LeanRuntime.prod!({valExpr}, {labelExpr}) \{ |{aVar}, {bVar}| [{aVar}, {cb}] }"
    | none, none =>
      some s!"LeanRuntime.prod!({valExpr}, {labelExpr})"
  | .adt nm =>
    if nm == "Prod" then none
    else adtGuards[nm]?.map fun gName =>
      if boundedAdts.contains nm then s!"_bounded{gName}({valExpr}, {labelExpr}, depth + 1)"
      else s!"{gName}({valExpr}, {labelExpr})"
  | .unit => none

/-- Names of the guarded ADTs that `ty` mentions, looking through `List`, `Option` and `Prod`. -/
private def guardedAdtRefs (adtGuards : Std.HashMap String String) : Ty -> List String
  | .adt nm => if nm != "Prod" && adtGuards.contains nm then [nm] else []
  | .list elem | .option elem => guardedAdtRefs adtGuards elem
  | .prod fstTy sndTy => guardedAdtRefs adtGuards fstTy ++ guardedAdtRefs adtGuards sndTy
  | .nat | .int | .bool | .string | .unit => []

private def adtFieldRefs (adtGuards : Std.HashMap String String) (adt : AdtInfo) : List String :=
  adt.ctors.flatMap fun c => c.fields.flatMap fun f => guardedAdtRefs adtGuards f.ty

def adtsReachableFrom (refsOf : String -> List String) :
    Nat -> Std.HashSet String -> List String -> Std.HashSet String
  | 0, seen, _ => seen
  | _, seen, [] => seen
  | fuel + 1, seen, nm :: rest =>
    if seen.contains nm then adtsReachableFrom refsOf fuel seen rest
    else adtsReachableFrom refsOf fuel (seen.insert nm) (refsOf nm ++ rest)

private def adtRefsTable (adtGuards : Std.HashMap String String) (adts : List AdtInfo) :
    Std.HashMap String (List String) :=
  adts.foldl (fun acc adt => acc.insert adt.name (adtFieldRefs adtGuards adt)) {}

/-- The ADTs that can contain a value of their own type (`ExprTree`, a rose tree through `List`,
mutually recursive types). Their depth is not bounded by the type, so their guard walks the input
with an explicit stack: Ruby recursion would overflow the VM stack on a deep input. -/
def recursiveAdtNames (adtGuards : Std.HashMap String String) (adts : List AdtInfo) : Std.HashSet String :=
  let refs := adtRefsTable adtGuards adts
  let refsOf := fun nm => refs.getD nm []
  let totalEdges := adts.foldl (fun acc a => acc + (refs.getD a.name []).length) 0
  let fuel := (adts.length + 1) * (adts.length + 2) + 2 * totalEdges
  Std.HashSet.ofList <| (adts.filter fun adt =>
    adtGuards.contains adt.name &&
      (adtsReachableFrom refsOf fuel {} (refsOf adt.name)).contains adt.name).map (fun a => a.name)

/-- The recursive ADTs and everything their fields mention: what `GUARD_SCHEMA` has to describe so
that one walk can check a whole value. -/
def guardSchemaAdtNames (adtGuards : Std.HashMap String String) (adts : List AdtInfo)
    (recursiveAdts : Std.HashSet String) : Std.HashSet String :=
  let refs := adtRefsTable adtGuards adts
  let initList := recursiveAdts.toList
  let totalEdges := adts.foldl (fun acc a => acc + (refs.getD a.name []).length) 0
  let fuel := (adts.length + 1) * (adts.length + 2) + totalEdges + initList.length
  adtsReachableFrom (fun nm => refs.getD nm []) fuel {} initList

private def printSchemaType (adtConsts : Std.HashMap String String) (adtGuards : Std.HashMap String String) :
    Ty -> String
  | .nat => ":nat"
  | .int => ":int"
  | .bool => ":bool"
  | .string => ":str"
  | .unit => ":pass"
  | .list elem => s!"[:list, {printSchemaType adtConsts adtGuards elem}]"
  | .option elem => s!"[:option, {printSchemaType adtConsts adtGuards elem}]"
  | .prod fstTy sndTy =>
    s!"[:prod, {printSchemaType adtConsts adtGuards fstTy}, {printSchemaType adtConsts adtGuards sndTy}]"
  | .adt nm =>
    if nm != "Prod" && adtGuards.contains nm then
      s!"[:adt, :{adtConsts.getD nm (toConstPart (shortLeanName nm))}]"
    else ":pass"

/-- `GUARD_SCHEMA`: the table `LeanRuntime.guard_adt!` walks for the ADTs in `schemaAdts`
(`guardSchemaAdtNames`); none when no ADT is recursive. Must be printed after the `Data.define`
constants it names. -/
def printGuardSchema (adtConsts : Std.HashMap String String) (ctorConsts : Std.HashMap String String)
    (adtGuards : Std.HashMap String String) (schemaAdts : Std.HashSet String) (adts : List AdtInfo) :
    Option String :=
  let entries := adts.filter (fun a => schemaAdts.contains a.name) |>.map fun adt =>
    let adtConst := adtConsts.getD adt.name (toConstPart (shortLeanName adt.name))
    let ctorLines := adt.ctors.map fun c =>
      let klass :=
        if adt.isStruct then adtConst
        else ctorConsts.getD c.name s!"{adtConst}::{toConstPart (shortLeanName c.name)}"
      let names := (memberNames c.fields).map fun n => s!"\"{n}\""
      let types := c.fields.map fun f => printSchemaType adtConsts adtGuards f.ty
      s!"    LeanRuntime::CtorShape.new({klass}, [{String.intercalate ", " names}], [{String.intercalate ", " types}])"
    s!"  {adtConst}: LeanRuntime::AdtShape.new(\"{adtConst}\", [\n{String.intercalate ",\n" ctorLines}\n  ])"
  if entries.isEmpty then none
  else some s!"GUARD_SCHEMA = \{\n{String.intercalate ",\n" entries}\n}.freeze\nprivate_constant :GUARD_SCHEMA"

/-- The `_guard_<name>!` method of `adt`. A recursive ADT gets two:

* `_bounded_guard_<name>!(value, name, depth)` is the plain Ruby-recursive guard, which gives up
  (`throw LeanRuntime::DEEP_INPUT`) once the input nests deeper than `MAX_BOUNDED_GUARD_DEPTH`, so
  it never gets near the Ruby VM stack limit;
* `_guard_<name>!(value, name)` runs it, and checks a deeper input with the explicit-stack walk of
  `LeanRuntime.guard_adt!` over `GUARD_SCHEMA` instead. The recursive version is about twice as fast
  on ordinary inputs, which is why it is kept for them. -/
def printAdtGuard (adtConsts : Std.HashMap String String) (ctorConsts : Std.HashMap String String)
    (adtGuards : Std.HashMap String String) (recursiveAdts : Std.HashSet String) (adt : AdtInfo) :
    Option String :=
  if adt.name == "Prod" then
    none
  else
    let adtConst := adtConsts.getD adt.name (toConstPart (shortLeanName adt.name))
    let guardName := adtGuards.getD adt.name s!"_guard_{toSnakeCase (shortLeanName adt.name)}!"
    let boundedAdts := if recursiveAdts.contains adt.name then recursiveAdts else {}
    let fieldGuard (rbF vName : String) (f : FieldInfo) : String :=
      (printTypeGuard adtGuards vName s!"#\{name}.{rbF}" f.ty 0 boundedAdts).getD vName
    let body :=
      if adt.isStruct then
        let fields := (adt.ctors[0]?).map (fun c => c.fields) |>.getD []
        let bodyLines :=
          [ s!"unless LeanRuntime::INSTANCE_OF.bind_call(value, {adtConst})",
            s!"  raise ArgumentError, \"#\{name} must be {adtConst}, got #\{LeanRuntime.describe_input(value)}\"",
            "end" ] ++
          (if fields.isEmpty then
            [s!"{adtConst}.new"]
          else
            let fieldVars := (fields.zip (memberNames fields)).zipIdx.map fun ((f, rbF), idx) =>
              let vName := s!"f_{idx}"
              (vName, fieldGuard rbF vName f)
            let destructLhs :=
              if fieldVars.length == 1 then s!"{fieldVars[0]!.1},"
              else String.intercalate ", " (fieldVars.map (fun fv => fv.1))
            let destructLine := s!"{destructLhs} = LeanRuntime::DATA_DECONSTRUCT.bind_call(value)"
            let canonArgs := fieldVars.map (fun fv => fv.2)
            [destructLine, s!"{adtConst}.new({String.intercalate ", " canonArgs})"])
        String.intercalate "\n" bodyLines
      else
        let armLines := adt.ctors.map fun c =>
          let fullConst := ctorConsts.getD c.name s!"{adtConst}::{toConstPart (shortLeanName c.name)}"
          let checkLine := s!"if LeanRuntime::INSTANCE_OF.bind_call(value, {fullConst})"
          let inner :=
            if c.fields.isEmpty then
              s!"  return {fullConst}.new"
            else
              let fieldVars := (c.fields.zip (memberNames c.fields)).zipIdx.map fun ((f, rbF), idx) =>
                let vName := s!"f_{idx}"
                (vName, fieldGuard rbF vName f)
              let destructLhs :=
                if fieldVars.length == 1 then s!"{fieldVars[0]!.1},"
                else String.intercalate ", " (fieldVars.map (fun fv => fv.1))
              let destructLine := s!"  {destructLhs} = LeanRuntime::DATA_DECONSTRUCT.bind_call(value)"
              let retLine := s!"  return {fullConst}.new({String.intercalate ", " (fieldVars.map (fun fv => fv.2))})"
              destructLine ++ "\n" ++ retLine
          checkLine ++ "\n" ++ inner ++ "\nend"
        let fallbackLine := s!"raise ArgumentError, \"#\{name} must be {adtConst}, got #\{LeanRuntime.describe_input(value)}\""
        String.intercalate "\n" (armLines ++ [fallbackLine])
    if recursiveAdts.contains adt.name then
      let entry := s!"def {guardName}(value, name = \"value\")\n  LeanRuntime.guard_recursive!(GUARD_SCHEMA, :{adtConst}, value, name) \{ _bounded{guardName}(value, name, 0) }\nend"
      let depthCheck := "throw LeanRuntime::DEEP_INPUT if depth > LeanRuntime::MAX_BOUNDED_GUARD_DEPTH"
      let bounded := s!"def _bounded{guardName}(value, name, depth)\n{indentLines 1 depthCheck}\n{indentLines 1 body}\nend"
      some (entry ++ "\n\n" ++ bounded)
    else
      some s!"def {guardName}(value, name = \"value\")\n{indentLines 1 body}\nend"

end LeanRuby.Emit
