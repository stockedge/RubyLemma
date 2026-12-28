import LeanRuby.Emit.MultiTarget
import LeanRuby.Rust.Keywords

/-!
# Total Safe Rust 1.96.1 Target Emitter (`LeanRuby.Emit.RustTarget`)

Provides total, structurally recursive (`termination_by sizeOf`) emitters from
`LeanRuby.CoreToRuby.RExpr` / `RMethod` / `RProgram` to safe Rust 1.96.1
(`pub fn ... -> i64 / bool`) using `div_euclid`, `rem_euclid`, and `.abs()`,
reusing `LeanRuby.Emit.MultiTarget` without duplicating AST or Python/Java/Kotlin
emitters.

All definitions in this file are total (0 `partial`) and pure ASCII.
-/

namespace LeanRuby.Emit.RustTarget

open LeanRuby.CoreToRuby
open LeanRuby.Emit.MultiTarget

/-- Total helper checking whether `pfx` is a prefix of `xs`. -/
def listHasPrefix (pfx xs : List Char) : Bool :=
  match pfx, xs with
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, x :: rest => (p == x) && listHasPrefix ps rest

/-- Total helper checking whether `needle` occurs as a contiguous sublist of `haystack`. -/
def listContainsSublist (needle haystack : List Char) : Bool :=
  match haystack with
  | [] => needle.isEmpty
  | _ :: rest => listHasPrefix needle haystack || listContainsSublist needle rest

/-- Total substring containment check over ASCII strings. -/
def strContainsSubstr (haystack needle : String) : Bool :=
  listContainsSublist needle.toList haystack.toList

/-- Formats an integer literal as an explicit Rust `i64` literal. -/
def rustIntLit (i : Int) : String :=
  if i < 0 then s!"({i}_i64)" else s!"{i}_i64"

/-- Maps Lean/CoreToRuby static types to safe Rust value types. -/
def rustTy : Ty -> String
  | .nat | .int => "i64"
  | .bool => "bool"
  | .string => "String"
  | .unit => "()"
  | _ => "i64"

mutual
/-- Total expression emitter from `RExpr` to safe Rust 1.96.1 syntax. -/
def emitRustExpr (e : RExpr) : String :=
  match e with
  | .litInt i => rustIntLit i
  | .litBool b => if b then "true" else "false"
  | .litStr s => s!"String::from({escapeTargetStr false s})"
  | .litNil => "()"
  | .raiseUnreach => "panic!(\"unreachable Lean branch\")"
  | .var x => sanitizeTargetIdent x
  | .prim op args =>
    match op, args with
    | .intLit i, [] => rustIntLit i
    | .boolLit b, [] => if b then "true" else "false"
    | .strLit s, [] => s!"String::from({escapeTargetStr false s})"
    | .nilLit, [] => "()"
    | .add, [a, b] => s!"({emitRustExpr a} + {emitRustExpr b})"
    | .sub, [a, b] => s!"({emitRustExpr a} - {emitRustExpr b})"
    | .mul, [a, b] => s!"({emitRustExpr a} * {emitRustExpr b})"
    | .neg, [a] => s!"(-({emitRustExpr a}))"
    | .natDiv, [a, b] => s!"lean_nat_div({emitRustExpr a}, {emitRustExpr b})"
    | .natMod, [a, b] => s!"lean_nat_mod({emitRustExpr a}, {emitRustExpr b})"
    | .intEdiv, [a, b] => s!"lean_int_ediv({emitRustExpr a}, {emitRustExpr b})"
    | .intEmod, [a, b] => s!"lean_int_emod({emitRustExpr a}, {emitRustExpr b})"
    | .intAbs, [a] => s!"({emitRustExpr a}).abs()"
    | .maxZero, [a] => s!"({emitRustExpr a}).max(0_i64)"
    | .maxZeroSub, [a, b] => s!"({emitRustExpr a} - {emitRustExpr b}).max(0_i64)"
    | .eq, [a, b] => s!"({emitRustExpr a} == {emitRustExpr b})"
    | .lt, [a, b] => s!"({emitRustExpr a} < {emitRustExpr b})"
    | .le, [a, b] => s!"({emitRustExpr a} <= {emitRustExpr b})"
    | .boolNot, [.prim .eq [a, b]] => s!"({emitRustExpr a} != {emitRustExpr b})"
    | .boolNot, [.prim .le [a, b]] => s!"({emitRustExpr a} > {emitRustExpr b})"
    | .boolNot, [.prim .lt [a, b]] => s!"({emitRustExpr a} >= {emitRustExpr b})"
    | .boolNot, [a] => s!"(!{emitRustExpr a})"
    | .boolAnd, [a, b] => s!"({emitRustExpr a} && {emitRustExpr b})"
    | .boolOr, [a, b] => s!"({emitRustExpr a} || {emitRustExpr b})"
    | .strAppend, [a, b] => "format!(\"{}{}\", " ++ emitRustExpr a ++ ", " ++ emitRustExpr b ++ ")"
    | .strLen, [a] => s!"(({emitRustExpr a}).chars().count() as i64)"
    | .intToStr, [a] => s!"({emitRustExpr a}).to_string()"
    | .boolToStr, [a] => s!"({emitRustExpr a}).to_string()"
    | .identity, [a] => emitRustExpr a
    | _, _ => "0_i64"
  | .dataNew _ _ _ => "()"
  | .dataField _ recv => emitRustExpr recv
  | .localAssign name rhs body =>
    s!"\{ let {sanitizeTargetIdent name} = {emitRustExpr rhs}; {emitRustExpr body} }"
  | .caseIn discr arms default? =>
    match arms, default? with
    | [{ ctorName := "Bool.true", binders := _, body := tBody },
       { ctorName := "Bool.false", binders := _, body := fBody }], none =>
      s!"(if {emitRustExpr discr} \{ {emitRustExpr tBody} } else \{ {emitRustExpr fBody} })"
    | [{ ctorName := "Bool.false", binders := _, body := fBody },
       { ctorName := "Bool.true", binders := _, body := tBody }], none =>
      s!"(if {emitRustExpr discr} \{ {emitRustExpr tBody} } else \{ {emitRustExpr fBody} })"
    | [{ ctorName := "Bool.true", binders := _, body := tBody }], some fBody =>
      s!"(if {emitRustExpr discr} \{ {emitRustExpr tBody} } else \{ {emitRustExpr fBody} })"
    | [{ ctorName := "Bool.false", binders := _, body := fBody }], some tBody =>
      s!"(if {emitRustExpr discr} \{ {emitRustExpr tBody} } else \{ {emitRustExpr fBody} })"
    | [], some d => emitRustExpr d
    | _, _ => "0_i64"
  | .send fn args =>
    s!"{sanitizeTargetIdent fn}({String.intercalate ", " (emitRustExprList args)})"
termination_by sizeOf e

/-- Total helper emitting an argument list for Rust function calls. -/
def emitRustExprList (args : List RExpr) : List String :=
  match args with
  | [] => []
  | a :: rest => emitRustExpr a :: emitRustExprList rest
termination_by sizeOf args
end

/-- Emits a single `pub fn` item in safe Rust 1.96.1. -/
def emitRustMethod (m : RMethod) : String :=
  let mName := sanitizeTargetIdent m.name
  let params := String.intercalate ", " (m.params.map fun p =>
    s!"{sanitizeTargetIdent p.name}: {rustTy p.ty}")
  let ret := rustTy m.retTy
  let body := emitRustExpr m.body
  s!"pub fn {mName}({params}) -> {ret} \{\n    {body}\n}"

/-- Lines of the header and Euclidean division/modulo helpers for an emitted Rust module. -/
def rustHeaderLines (modName : String) : List String :=
  [ "// Auto-generated by LeanRuby.Emit.RustTarget (Rust 1.96.1)",
    s!"// Module: {modName}",
    "#![allow(unused_parens, dead_code)]",
    "",
    "fn lean_nat_div(a: i64, b: i64) -> i64 {",
    "    if b == 0 { 0 } else { a.div_euclid(b) }",
    "}",
    "",
    "fn lean_nat_mod(a: i64, b: i64) -> i64 {",
    "    if b == 0 { a } else { a.rem_euclid(b) }",
    "}",
    "",
    "fn lean_int_ediv(a: i64, b: i64) -> i64 {",
    "    if b == 0 { 0 } else { a.div_euclid(b) }",
    "}",
    "",
    "fn lean_int_emod(a: i64, b: i64) -> i64 {",
    "    if b == 0 { a } else { a.rem_euclid(b) }",
    "}" ]

/-- Header and Euclidean division/modulo helpers for an emitted Rust module. -/
def rustModuleHeader (modName : String) : String :=
  String.intercalate "\n" (rustHeaderLines modName)

/-- Emits a complete standalone safe Rust 1.96.1 module for `prog`. -/
def emitRustModule (prog : RProgram) (modName : String) : String :=
  let methods := prog.methods.map emitRustMethod
  String.intercalate "\n\n" ([rustModuleHeader modName] ++ methods) ++ "\n"

private def validateRustMethodNames (seen : List String) : List RMethod -> Option String
  | [] => none
  | m :: rest =>
    if !isValidRustName m.name then
      some s!"invalid rust function name `{m.name}`"
    else if seen.contains m.name then
      some s!"duplicate rust function name `{m.name}`"
    else
      match m.params.find? (fun p => !isValidRustName p.name) with
      | some p => some s!"invalid rust parameter name `{p.name}` in function `{m.name}`"
      | none => validateRustMethodNames (m.name :: seen) rest

/-- Validated Rust module emitter: rejects invalid or reserved Rust identifiers,
empty method lists, and duplicate or malformed function/parameter names. -/
def emitRustModule? (prog : RProgram) (modName : String) : Except String String :=
  if !isValidRustName modName then
    .error s!"invalid rust module name `{modName}`"
  else if prog.methods.isEmpty then
    .error "cannot emit empty program (no methods)"
  else
    match validateRustMethodNames [] prog.methods with
    | some err => .error err
    | none => .ok (emitRustModule prog modName)

/-- Bundle of emitted non-Ruby target sources (Python 3.12, Java 21, Kotlin 2.2.21,
and Rust 1.96.1) paired with the Ruby target emitted by `LeanRuby.Emit.Program`. -/
structure FiveTargetsBundle where
  python : String
  java : String
  kotlin : String
  rust : String
  deriving Repr, BEq

/-- Emits Python 3.12, Java 21, Kotlin 2.2.21, and safe Rust 1.96.1 sources from a
single Lean `RProgram` with fail-closed validation across all target names. -/
def emitFiveTargets (prog : RProgram) (className modName : String) :
    Except String FiveTargetsBundle := do
  let py <- emitMultiTarget? .python prog modName
  let jv <- emitMultiTarget? .java prog className
  let kt <- emitMultiTarget? .kotlin prog className
  let rs <- emitRustModule? prog modName
  pure { python := py, java := jv, kotlin := kt, rust := rs }

end LeanRuby.Emit.RustTarget
