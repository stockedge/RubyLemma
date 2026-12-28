import LeanRuby.CoreToRuby.RubyAST
import LeanRuby.Emit.Naming

/-!
# Total Multi-Target Emitter (Lean 4 `RExpr` / `RProgram` -> Python 3.12, Java 21, Kotlin 2.2.21)

Provides total, structurally recursive (`termination_by sizeOf`) emitters from
`LeanRuby.CoreToRuby.RExpr` and `LeanRuby.CoreToRuby.RProgram` to:

- Python 3.12 (`emitPythonExpr`, `emitPythonModule`)
- Java 21 (`emitJavaExpr`, `emitJavaClass`)
- Kotlin 2.2.21 (`emitKotlinExpr`, `emitKotlinObject`)

All definitions in this file are total (no non-terminating recursion) and pure ASCII.
-/

namespace LeanRuby.Emit.MultiTarget

open LeanRuby.CoreToRuby

/-- Supported non-Ruby target languages for the W225 multi-target emitter. -/
inductive TargetLang where
  | python
  | java
  | kotlin
  deriving BEq, DecidableEq, Repr

/-- Reserved keywords across Python 3.12, Java 21, and Kotlin 2.2.21 that cannot be
used verbatim as module, class, object, method, or variable names. -/
def targetReservedKeywords : List String :=
  [ "False", "None", "True", "and", "as", "assert", "async", "await", "break",
    "case", "catch", "class", "continue", "def", "default", "del", "do", "elif",
    "else", "enum", "except", "extends", "false", "final", "finally", "for",
    "from", "fun", "global", "goto", "if", "implements", "import", "in",
    "instanceof", "interface", "is", "lambda", "match", "native", "new",
    "nonlocal", "not", "null", "object", "or", "package", "pass", "private",
    "protected", "public", "raise", "return", "static", "super", "switch",
    "synchronized", "this", "throw", "throws", "true", "try", "val", "var",
    "void", "when", "while", "with", "yield", "long", "int", "boolean",
    "String", "Long", "Boolean", "Object", "Unit", "Any" ]

def isAsciiAlpha (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

def isAsciiDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

def isAsciiIdentCont (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c || c == '_'

/-- Checks whether `s` is a safe ASCII identifier valid across Python, Java, and Kotlin. -/
def isValidTargetName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | first :: rest =>
    isAsciiAlpha first &&
    rest.all isAsciiIdentCont &&
    !(targetReservedKeywords.contains s)

/-- Sanitizes an identifier for Python, Java, and Kotlin while preserving already valid names. -/
def sanitizeTargetIdent (raw : String) : String :=
  if isValidTargetName raw then
    raw
  else
    let base := LeanRuby.Emit.toSnakeCase (LeanRuby.Emit.shortLeanName raw)
    if isValidTargetName base then base else s!"v_{base}"

/-- Escapes a string literal for Python, Java, or Kotlin (`escapeDollar = true` for Kotlin). -/
def escapeTargetStrChars (escapeDollar : Bool) : List Char -> String
  | [] => ""
  | '\\' :: cs => "\\\\" ++ escapeTargetStrChars escapeDollar cs
  | '"' :: cs => "\\\"" ++ escapeTargetStrChars escapeDollar cs
  | '\n' :: cs => "\\n" ++ escapeTargetStrChars escapeDollar cs
  | '\r' :: cs => "\\r" ++ escapeTargetStrChars escapeDollar cs
  | '\t' :: cs => "\\t" ++ escapeTargetStrChars escapeDollar cs
  | '$' :: cs =>
    (if escapeDollar then "\\$" else "$") ++ escapeTargetStrChars escapeDollar cs
  | c :: cs => String.singleton c ++ escapeTargetStrChars escapeDollar cs

def escapeTargetStr (escapeDollar : Bool) (s : String) : String :=
  "\"" ++ escapeTargetStrChars escapeDollar s.toList ++ "\""

def pythonIntLit (i : Int) : String :=
  if i < 0 then s!"({i})" else toString i

def jvmLongLit (i : Int) : String :=
  if i < 0 then s!"({i}L)" else s!"{i}L"

def pythonTy : Ty -> String
  | .nat | .int => "int"
  | .bool => "bool"
  | .string => "str"
  | .unit => "None"
  | _ => "object"

def javaTy : Ty -> String
  | .nat | .int => "long"
  | .bool => "boolean"
  | .string => "String"
  | _ => "Object"

def kotlinTy : Ty -> String
  | .nat | .int => "Long"
  | .bool => "Boolean"
  | .string => "String"
  | .unit => "Unit"
  | _ => "Any"

mutual
/-- Total expression emitter from `RExpr` to Python 3.12 syntax. -/
def emitPythonExpr (e : RExpr) : String :=
  match e with
  | .litInt i => pythonIntLit i
  | .litBool b => if b then "True" else "False"
  | .litStr s => escapeTargetStr false s
  | .litNil => "None"
  | .raiseUnreach => "(_ for _ in ()).throw(RuntimeError(\"unreachable Lean branch\"))"
  | .var x => sanitizeTargetIdent x
  | .prim op args =>
    match op, args with
    | .intLit i, [] => pythonIntLit i
    | .boolLit b, [] => if b then "True" else "False"
    | .strLit s, [] => escapeTargetStr false s
    | .nilLit, [] => "None"
    | .add, [a, b] => s!"({emitPythonExpr a} + {emitPythonExpr b})"
    | .sub, [a, b] => s!"({emitPythonExpr a} - {emitPythonExpr b})"
    | .mul, [a, b] => s!"({emitPythonExpr a} * {emitPythonExpr b})"
    | .neg, [a] => s!"(-({emitPythonExpr a}))"
    | .natDiv, [a, b] => s!"_lean_nat_div({emitPythonExpr a}, {emitPythonExpr b})"
    | .natMod, [a, b] => s!"_lean_nat_mod({emitPythonExpr a}, {emitPythonExpr b})"
    | .intEdiv, [a, b] => s!"_lean_int_ediv({emitPythonExpr a}, {emitPythonExpr b})"
    | .intEmod, [a, b] => s!"_lean_int_emod({emitPythonExpr a}, {emitPythonExpr b})"
    | .intAbs, [a] => s!"abs({emitPythonExpr a})"
    | .maxZero, [a] => s!"max({emitPythonExpr a}, 0)"
    | .maxZeroSub, [a, b] => s!"max(({emitPythonExpr a} - {emitPythonExpr b}), 0)"
    | .eq, [a, b] => s!"({emitPythonExpr a} == {emitPythonExpr b})"
    | .lt, [a, b] => s!"({emitPythonExpr a} < {emitPythonExpr b})"
    | .le, [a, b] => s!"({emitPythonExpr a} <= {emitPythonExpr b})"
    | .boolNot, [.prim .eq [a, b]] => s!"({emitPythonExpr a} != {emitPythonExpr b})"
    | .boolNot, [.prim .le [a, b]] => s!"({emitPythonExpr a} > {emitPythonExpr b})"
    | .boolNot, [.prim .lt [a, b]] => s!"({emitPythonExpr a} >= {emitPythonExpr b})"
    | .boolNot, [a] => s!"(not {emitPythonExpr a})"
    | .boolAnd, [a, b] => s!"({emitPythonExpr a} and {emitPythonExpr b})"
    | .boolOr, [a, b] => s!"({emitPythonExpr a} or {emitPythonExpr b})"
    | .strAppend, [a, b] => s!"({emitPythonExpr a} + {emitPythonExpr b})"
    | .strLen, [a] => s!"len({emitPythonExpr a})"
    | .intToStr, [a] => s!"str({emitPythonExpr a})"
    | .boolToStr, [a] => s!"(\"true\" if {emitPythonExpr a} else \"false\")"
    | .identity, [a] => emitPythonExpr a
    | _, _ => "None"
  | .dataNew _ _ _ => "None"
  | .dataField _ recv => emitPythonExpr recv
  | .localAssign name rhs body =>
    s!"((lambda {sanitizeTargetIdent name}: {emitPythonExpr body})({emitPythonExpr rhs}))"
  | .caseIn discr arms default? =>
    match arms, default? with
    | [{ ctorName := "Bool.true", binders := _, body := tBody },
       { ctorName := "Bool.false", binders := _, body := fBody }], none =>
      s!"({emitPythonExpr tBody} if {emitPythonExpr discr} else {emitPythonExpr fBody})"
    | [{ ctorName := "Bool.false", binders := _, body := fBody },
       { ctorName := "Bool.true", binders := _, body := tBody }], none =>
      s!"({emitPythonExpr tBody} if {emitPythonExpr discr} else {emitPythonExpr fBody})"
    | [{ ctorName := "Bool.true", binders := _, body := tBody }], some fBody =>
      s!"({emitPythonExpr tBody} if {emitPythonExpr discr} else {emitPythonExpr fBody})"
    | [{ ctorName := "Bool.false", binders := _, body := fBody }], some tBody =>
      s!"({emitPythonExpr tBody} if {emitPythonExpr discr} else {emitPythonExpr fBody})"
    | [], some d => emitPythonExpr d
    | _, _ => "None"
  | .send fn args =>
    s!"{sanitizeTargetIdent fn}({String.intercalate ", " (emitPythonExprList args)})"
termination_by sizeOf e

def emitPythonExprList (args : List RExpr) : List String :=
  match args with
  | [] => []
  | a :: rest => emitPythonExpr a :: emitPythonExprList rest
termination_by sizeOf args
end

mutual
/-- Total expression emitter from `RExpr` to Java 21 syntax. -/
def emitJavaExpr (e : RExpr) : String :=
  match e with
  | .litInt i => jvmLongLit i
  | .litBool b => if b then "true" else "false"
  | .litStr s => escapeTargetStr false s
  | .litNil => "null"
  | .raiseUnreach => "((java.util.function.LongSupplier) () -> { throw new IllegalStateException(\"unreachable Lean branch\"); }).getAsLong()"
  | .var x => sanitizeTargetIdent x
  | .prim op args =>
    match op, args with
    | .intLit i, [] => jvmLongLit i
    | .boolLit b, [] => if b then "true" else "false"
    | .strLit s, [] => escapeTargetStr false s
    | .nilLit, [] => "null"
    | .add, [a, b] => s!"({emitJavaExpr a} + {emitJavaExpr b})"
    | .sub, [a, b] => s!"({emitJavaExpr a} - {emitJavaExpr b})"
    | .mul, [a, b] => s!"({emitJavaExpr a} * {emitJavaExpr b})"
    | .neg, [a] => s!"(-({emitJavaExpr a}))"
    | .natDiv, [a, b] => s!"_leanNatDiv({emitJavaExpr a}, {emitJavaExpr b})"
    | .natMod, [a, b] => s!"_leanNatMod({emitJavaExpr a}, {emitJavaExpr b})"
    | .intEdiv, [a, b] => s!"_leanIntEdiv({emitJavaExpr a}, {emitJavaExpr b})"
    | .intEmod, [a, b] => s!"_leanIntEmod({emitJavaExpr a}, {emitJavaExpr b})"
    | .intAbs, [a] => s!"Math.abs({emitJavaExpr a})"
    | .maxZero, [a] => s!"Math.max({emitJavaExpr a}, 0L)"
    | .maxZeroSub, [a, b] => s!"Math.max(({emitJavaExpr a} - {emitJavaExpr b}), 0L)"
    | .eq, [a, b] => s!"({emitJavaExpr a} == {emitJavaExpr b})"
    | .lt, [a, b] => s!"({emitJavaExpr a} < {emitJavaExpr b})"
    | .le, [a, b] => s!"({emitJavaExpr a} <= {emitJavaExpr b})"
    | .boolNot, [.prim .eq [a, b]] => s!"({emitJavaExpr a} != {emitJavaExpr b})"
    | .boolNot, [.prim .le [a, b]] => s!"({emitJavaExpr a} > {emitJavaExpr b})"
    | .boolNot, [.prim .lt [a, b]] => s!"({emitJavaExpr a} >= {emitJavaExpr b})"
    | .boolNot, [a] => s!"(!{emitJavaExpr a})"
    | .boolAnd, [a, b] => s!"({emitJavaExpr a} && {emitJavaExpr b})"
    | .boolOr, [a, b] => s!"({emitJavaExpr a} || {emitJavaExpr b})"
    | .strAppend, [a, b] => s!"({emitJavaExpr a} + {emitJavaExpr b})"
    | .strLen, [a] => s!"((long) ({emitJavaExpr a}).length())"
    | .intToStr, [a] => s!"Long.toString({emitJavaExpr a})"
    | .boolToStr, [a] => s!"Boolean.toString({emitJavaExpr a})"
    | .identity, [a] => emitJavaExpr a
    | _, _ => "0L"
  | .dataNew _ _ _ => "null"
  | .dataField _ recv => emitJavaExpr recv
  | .localAssign name rhs body =>
    s!"(switch (0) \{ default -> \{ var {sanitizeTargetIdent name} = {emitJavaExpr rhs}; yield {emitJavaExpr body}; } })"
  | .caseIn discr arms default? =>
    match arms, default? with
    | [{ ctorName := "Bool.true", binders := _, body := tBody },
       { ctorName := "Bool.false", binders := _, body := fBody }], none =>
      s!"({emitJavaExpr discr} ? {emitJavaExpr tBody} : {emitJavaExpr fBody})"
    | [{ ctorName := "Bool.false", binders := _, body := fBody },
       { ctorName := "Bool.true", binders := _, body := tBody }], none =>
      s!"({emitJavaExpr discr} ? {emitJavaExpr tBody} : {emitJavaExpr fBody})"
    | [{ ctorName := "Bool.true", binders := _, body := tBody }], some fBody =>
      s!"({emitJavaExpr discr} ? {emitJavaExpr tBody} : {emitJavaExpr fBody})"
    | [{ ctorName := "Bool.false", binders := _, body := fBody }], some tBody =>
      s!"({emitJavaExpr discr} ? {emitJavaExpr tBody} : {emitJavaExpr fBody})"
    | [], some d => emitJavaExpr d
    | _, _ => "0L"
  | .send fn args =>
    s!"{sanitizeTargetIdent fn}({String.intercalate ", " (emitJavaExprList args)})"
termination_by sizeOf e

def emitJavaExprList (args : List RExpr) : List String :=
  match args with
  | [] => []
  | a :: rest => emitJavaExpr a :: emitJavaExprList rest
termination_by sizeOf args
end

mutual
/-- Total expression emitter from `RExpr` to Kotlin 2.2.21 syntax. -/
def emitKotlinExpr (e : RExpr) : String :=
  match e with
  | .litInt i => jvmLongLit i
  | .litBool b => if b then "true" else "false"
  | .litStr s => escapeTargetStr true s
  | .litNil => "null"
  | .raiseUnreach => "error(\"unreachable Lean branch\")"
  | .var x => sanitizeTargetIdent x
  | .prim op args =>
    match op, args with
    | .intLit i, [] => jvmLongLit i
    | .boolLit b, [] => if b then "true" else "false"
    | .strLit s, [] => escapeTargetStr true s
    | .nilLit, [] => "null"
    | .add, [a, b] => s!"({emitKotlinExpr a} + {emitKotlinExpr b})"
    | .sub, [a, b] => s!"({emitKotlinExpr a} - {emitKotlinExpr b})"
    | .mul, [a, b] => s!"({emitKotlinExpr a} * {emitKotlinExpr b})"
    | .neg, [a] => s!"(-({emitKotlinExpr a}))"
    | .natDiv, [a, b] => s!"leanNatDiv({emitKotlinExpr a}, {emitKotlinExpr b})"
    | .natMod, [a, b] => s!"leanNatMod({emitKotlinExpr a}, {emitKotlinExpr b})"
    | .intEdiv, [a, b] => s!"leanIntEdiv({emitKotlinExpr a}, {emitKotlinExpr b})"
    | .intEmod, [a, b] => s!"leanIntEmod({emitKotlinExpr a}, {emitKotlinExpr b})"
    | .intAbs, [a] => s!"Math.abs({emitKotlinExpr a})"
    | .maxZero, [a] => s!"Math.max({emitKotlinExpr a}, 0L)"
    | .maxZeroSub, [a, b] => s!"Math.max(({emitKotlinExpr a} - {emitKotlinExpr b}), 0L)"
    | .eq, [a, b] => s!"({emitKotlinExpr a} == {emitKotlinExpr b})"
    | .lt, [a, b] => s!"({emitKotlinExpr a} < {emitKotlinExpr b})"
    | .le, [a, b] => s!"({emitKotlinExpr a} <= {emitKotlinExpr b})"
    | .boolNot, [.prim .eq [a, b]] => s!"({emitKotlinExpr a} != {emitKotlinExpr b})"
    | .boolNot, [.prim .le [a, b]] => s!"({emitKotlinExpr a} > {emitKotlinExpr b})"
    | .boolNot, [.prim .lt [a, b]] => s!"({emitKotlinExpr a} >= {emitKotlinExpr b})"
    | .boolNot, [a] => s!"(!{emitKotlinExpr a})"
    | .boolAnd, [a, b] => s!"({emitKotlinExpr a} && {emitKotlinExpr b})"
    | .boolOr, [a, b] => s!"({emitKotlinExpr a} || {emitKotlinExpr b})"
    | .strAppend, [a, b] => s!"({emitKotlinExpr a} + {emitKotlinExpr b})"
    | .strLen, [a] => s!"({emitKotlinExpr a}).length.toLong()"
    | .intToStr, [a] => s!"({emitKotlinExpr a}).toString()"
    | .boolToStr, [a] => s!"({emitKotlinExpr a}).toString()"
    | .identity, [a] => emitKotlinExpr a
    | _, _ => "0L"
  | .dataNew _ _ _ => "null"
  | .dataField _ recv => emitKotlinExpr recv
  | .localAssign name rhs body =>
    s!"run \{ val {sanitizeTargetIdent name} = {emitKotlinExpr rhs}; {emitKotlinExpr body} }"
  | .caseIn discr arms default? =>
    match arms, default? with
    | [{ ctorName := "Bool.true", binders := _, body := tBody },
       { ctorName := "Bool.false", binders := _, body := fBody }], none =>
      s!"(if ({emitKotlinExpr discr}) {emitKotlinExpr tBody} else {emitKotlinExpr fBody})"
    | [{ ctorName := "Bool.false", binders := _, body := fBody },
       { ctorName := "Bool.true", binders := _, body := tBody }], none =>
      s!"(if ({emitKotlinExpr discr}) {emitKotlinExpr tBody} else {emitKotlinExpr fBody})"
    | [{ ctorName := "Bool.true", binders := _, body := tBody }], some fBody =>
      s!"(if ({emitKotlinExpr discr}) {emitKotlinExpr tBody} else {emitKotlinExpr fBody})"
    | [{ ctorName := "Bool.false", binders := _, body := fBody }], some tBody =>
      s!"(if ({emitKotlinExpr discr}) {emitKotlinExpr tBody} else {emitKotlinExpr fBody})"
    | [], some d => emitKotlinExpr d
    | _, _ => "0L"
  | .send fn args =>
    s!"{sanitizeTargetIdent fn}({String.intercalate ", " (emitKotlinExprList args)})"
termination_by sizeOf e

def emitKotlinExprList (args : List RExpr) : List String :=
  match args with
  | [] => []
  | a :: rest => emitKotlinExpr a :: emitKotlinExprList rest
termination_by sizeOf args
end

private def emitPythonMethod (m : RMethod) : String :=
  let mName := sanitizeTargetIdent m.name
  let params := String.intercalate ", " (m.params.map fun p =>
    s!"{sanitizeTargetIdent p.name}: {pythonTy p.ty}")
  let ret := pythonTy m.retTy
  let body := emitPythonExpr m.body
  s!"def {mName}({params}) -> {ret}:\n    return {body}"

/-- Emits a complete standalone Python 3.12 module for `prog`. -/
def emitPythonModule (prog : RProgram) (modName : String) : String :=
  let header :=
    [ s!"# Auto-generated by LeanRuby.Emit.MultiTarget (Python 3.12)",
      s!"# Module: {modName}",
      "",
      "def _lean_nat_div(a: int, b: int) -> int:",
      "    return 0 if b == 0 else a // b",
      "",
      "def _lean_nat_mod(a: int, b: int) -> int:",
      "    return a if b == 0 else a % b",
      "",
      "def _lean_int_ediv(a: int, b: int) -> int:",
      "    return 0 if b == 0 else (a // b if b > 0 else -(a // (-b)))",
      "",
      "def _lean_int_emod(a: int, b: int) -> int:",
      "    return a if b == 0 else a % abs(b)" ]
  let methods := prog.methods.map emitPythonMethod
  String.intercalate "\n\n" ([String.intercalate "\n" header] ++ methods) ++ "\n"

private def emitJavaMethod (m : RMethod) : String :=
  let mName := sanitizeTargetIdent m.name
  let params := String.intercalate ", " (m.params.map fun p =>
    s!"{javaTy p.ty} {sanitizeTargetIdent p.name}")
  let ret := javaTy m.retTy
  let body := emitJavaExpr m.body
  s!"    public static {ret} {mName}({params}) \{\n        return {body};\n    }"

/-- Emits a complete standalone Java 21 `public final class` for `prog`. -/
def emitJavaClass (prog : RProgram) (className : String) : String :=
  let helpers :=
    [ s!"// Auto-generated by LeanRuby.Emit.MultiTarget (Java 21)",
      s!"public final class {className} \{",
      s!"    private {className}() \{}",
      "",
      "    private static long _leanNatDiv(long a, long b) {",
      "        return b == 0L ? 0L : Math.floorDiv(a, b);",
      "    }",
      "",
      "    private static long _leanNatMod(long a, long b) {",
      "        return b == 0L ? a : Math.floorMod(a, b);",
      "    }",
      "",
      "    private static long _leanIntEdiv(long a, long b) {",
      "        return b == 0L ? 0L : (b > 0L ? Math.floorDiv(a, b) : -Math.floorDiv(a, -b));",
      "    }",
      "",
      "    private static long _leanIntEmod(long a, long b) {",
      "        return b == 0L ? a : Math.floorMod(a, Math.abs(b));",
      "    }" ]
  let methods := prog.methods.map emitJavaMethod
  String.intercalate "\n\n" ([String.intercalate "\n" helpers] ++ methods) ++ "\n}\n"

private def emitKotlinMethod (m : RMethod) : String :=
  let mName := sanitizeTargetIdent m.name
  let params := String.intercalate ", " (m.params.map fun p =>
    s!"{sanitizeTargetIdent p.name}: {kotlinTy p.ty}")
  let ret := kotlinTy m.retTy
  let body := emitKotlinExpr m.body
  s!"    fun {mName}({params}): {ret} =\n        {body}"

/-- Emits a complete standalone Kotlin 2.2.21 `object` for `prog`. -/
def emitKotlinObject (prog : RProgram) (objectName : String) : String :=
  let helpers :=
    [ s!"// Auto-generated by LeanRuby.Emit.MultiTarget (Kotlin 2.2.21)",
      s!"object {objectName} \{",
      "    fun leanNatDiv(a: Long, b: Long): Long =",
      "        if (b == 0L) 0L else Math.floorDiv(a, b)",
      "",
      "    fun leanNatMod(a: Long, b: Long): Long =",
      "        if (b == 0L) a else Math.floorMod(a, b)",
      "",
      "    fun leanIntEdiv(a: Long, b: Long): Long =",
      "        if (b == 0L) 0L else if (b > 0L) Math.floorDiv(a, b) else -Math.floorDiv(a, -b)",
      "",
      "    fun leanIntEmod(a: Long, b: Long): Long =",
      "        if (b == 0L) a else Math.floorMod(a, Math.abs(b))" ]
  let methods := prog.methods.map emitKotlinMethod
  String.intercalate "\n\n" ([String.intercalate "\n" helpers] ++ methods) ++ "\n}\n"

private def validateMethodNames (seen : List String) : List RMethod -> Option String
  | [] => none
  | m :: rest =>
    if !isValidTargetName m.name then
      some s!"invalid method name `{m.name}`"
    else if seen.contains m.name then
      some s!"duplicate method name `{m.name}`"
    else
      match m.params.find? (fun p => !isValidTargetName p.name) with
      | some p => some s!"invalid parameter name `{p.name}` in method `{m.name}`"
      | none => validateMethodNames (m.name :: seen) rest

/-- Validated multi-target emitter: rejects invalid target names, empty method lists,
or malformed/duplicate method or parameter identifiers. -/
def emitMultiTarget? (lang : TargetLang) (prog : RProgram) (name : String) :
    Except String String :=
  if !isValidTargetName name then
    .error s!"invalid target module/class/object name `{name}`"
  else if prog.methods.isEmpty then
    .error "cannot emit empty program (no methods)"
  else
    match validateMethodNames [] prog.methods with
    | some err => .error err
    | none =>
      match lang with
      | .python => .ok (emitPythonModule prog name)
      | .java => .ok (emitJavaClass prog name)
      | .kotlin => .ok (emitKotlinObject prog name)

end LeanRuby.Emit.MultiTarget
