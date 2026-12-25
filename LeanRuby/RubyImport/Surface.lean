/-!
# Surface syntax of the Ruby subset that `import-ruby` accepts

What `ParsePrism.lean` produces from Prism's JSON, before any typing. Every constructor carries the
source position of the Ruby node, so a rejected construct is reported as `file:line:column`.

The subset is pure first-order code: `Integer`, `bool` and `String` values, local variables,
`if`/`unless`/ternary, guard clauses (`return x if c`), `&&`/`||`/`!`, arithmetic and comparison
operators, and calls to the other methods of the same module. Anything else is rejected at parse
time, never approximated.
-/

namespace LeanRuby.RubyImport

structure SourcePos where
  line : Nat
  /-- 1-based, like the columns editors and `ruby -c` show (Prism's own columns are 0-based). -/
  column : Nat
  deriving Repr, BEq, Inhabited

/-- `path:line:column`, the prefix every import error carries. -/
def SourcePos.render (pos : SourcePos) (path : String) : String :=
  s!"{path}:{pos.line}:{pos.column}"

/-- The RBS types the importer maps to Lean: `Integer` to `Int`, `bool` to `Bool`, `String` to
`String`, `Date` to an exact astronomical-Julian-day rational pair with ordered comparison and
integer day shifts, a symbol-union alias
(`type role = :admin | :operator`) to an `inductive`, an RBS class to
a `structure` whose fields are its zero-argument methods, `T?` to `Option T` and `Array[T]` to `List T`. `named` refers to
an enum alias or a class of the RBS file. Others (`Array[T]`, `Float`, ...) are rejected, and only
when something imported actually uses them. -/
inductive RbType where
  | integer
  | bool
  | string
  | void
  | named (name : String)
  | option (inner : RbType)
  | list (element : RbType)
  deriving Repr, BEq, DecidableEq, Inhabited

def RbType.rbsName : RbType → String
  | .integer => "Integer"
  | .bool => "bool"
  | .string => "String"
  | .void => "void"
  | .named name => name
  | .option inner => s!"{inner.rbsName}?"
  | .list element => s!"Array[{element.rbsName}]"

mutual
  inductive RbExpr where
    | int (pos : SourcePos) (value : Int)
    | bool (pos : SourcePos) (value : Bool)
    | str (pos : SourcePos) (value : String)
    | regexp (pos : SourcePos) (pattern : String)
    | var (pos : SourcePos) (name : String)
    /-- A constant used as a call receiver, as in `PaidLeave.remaining(...)`. -/
    | constRef (pos : SourcePos) (name : String)
    /-- Method call or operator: `a + b` is `call (some a) "+" [b]`, `-a` is `call (some a) "-@" []`. -/
    | call (pos : SourcePos) (receiver : Option RbExpr) (name : String) (args : List RbExpr)
    | and (pos : SourcePos) (lhs rhs : RbExpr)
    | or (pos : SourcePos) (lhs rhs : RbExpr)
    /-- `if`, `unless` (parsed as `if` on the negated condition), `elsif` (a nested `ifE`) and `?:`. -/
    | ifE (pos : SourcePos) (cond : RbExpr) (thenBody : List RbStmt) (elseBody : Option (List RbStmt))
    | array (pos : SourcePos) (elements : List RbExpr)
    /-- `:admin`; which enum it belongs to is decided from the RBS enums. -/
    | sym (pos : SourcePos) (name : String)
    | nil (pos : SourcePos)
    /-- `receiver&.name(args)`: nil if the receiver is nil. -/
    | safeCall (pos : SourcePos) (receiver : RbExpr) (name : String) (args : List RbExpr)
    /-- `receiver.name(args) { |param| body }`: `any?`, `all?`, `map`, `select`, ... -/
    | blockCall (pos : SourcePos) (receiver : RbExpr) (name : String) (args : List RbExpr)
        (param : String) (body : List RbStmt)
    /-- `receiver.name(args) { body }` with no block parameters (used by Level 2 `transaction`). -/
    | unitBlockCall (pos : SourcePos) (receiver : RbExpr) (name : String) (args : List RbExpr)
        (body : List RbStmt)
    /-- `receiver&.name(args) { |param| body }`: nil if the receiver is nil. -/
    | safeBlockCall (pos : SourcePos) (receiver : RbExpr) (name : String) (args : List RbExpr)
        (param : String) (body : List RbStmt)
    /-- An `each_with_index` block with separate element and Integer index parameters. -/
    | indexedBlockCall (pos : SourcePos) (receiver : RbExpr) (name : String) (args : List RbExpr)
        (param indexParam : String) (body : List RbStmt)
    /-- `case subject when a, b then ... else ... end`; each clause is its values and its body. -/
    | caseWhen (pos : SourcePos) (subject : RbExpr) (clauses : List (List RbExpr × List RbStmt))
        (elseBody : Option (List RbStmt))
    /-- `key: value, ...` (a keyword argument list or a `{ key: value }` literal). Only the relation
    methods `where`, `exists?` and `find_by` accept it, as a list of field tests (or keyword arguments to an imported method). -/
    | hash (pos : SourcePos) (pairs : List (String × RbExpr))
    /-- `lo..hi` or `lo...hi` integer range for `.cover?`, `.include?`, and `case/when`. -/
    | range (pos : SourcePos) (lo hi : RbExpr) (excludeEnd : Bool)

  inductive RbStmt where
    | assign (pos : SourcePos) (name : String) (value : RbExpr)
    | expr (pos : SourcePos) (value : RbExpr)
    | ret (pos : SourcePos) (value : RbExpr)
    | next (pos : SourcePos)
end

instance : Inhabited RbExpr := ⟨.nil default⟩

def RbExpr.pos : RbExpr → SourcePos
  | .int pos _ | .bool pos _ | .str pos _ | .regexp pos _ | .var pos _ | .constRef pos _
  | .call pos _ _ _ | .and pos _ _ | .or pos _ _ | .ifE pos _ _ _ | .array pos _ | .sym pos _ | .nil pos
  | .safeCall pos _ _ _ | .caseWhen pos _ _ _ | .blockCall pos _ _ _ _ _ | .unitBlockCall pos _ _ _ _ | .safeBlockCall pos _ _ _ _ _
  | .indexedBlockCall pos _ _ _ _ _ _ | .hash pos _
  | .range pos _ _ _ => pos

def RbStmt.pos : RbStmt → SourcePos
  | .assign pos _ _ | .expr pos _ | .ret pos _ | .next pos => pos

inductive RbParamKind where
  | requiredPositional
  | optionalPositional (defaultExpr : RbExpr)
  | requiredKeyword
  | optionalKeyword (defaultExpr : RbExpr)

structure RbParam where
  name : String
  pos : SourcePos
  kind : RbParamKind := .requiredPositional

def RbParam.isKeyword (p : RbParam) : Bool :=
  match p.kind with
  | .requiredKeyword | .optionalKeyword _ => true
  | _ => false

def RbParam.isOptional (p : RbParam) : Bool :=
  match p.kind with
  | .optionalPositional _ | .optionalKeyword _ => true
  | _ => false

def RbParam.defaultExpr? (p : RbParam) : Option RbExpr :=
  match p.kind with
  | .optionalPositional e | .optionalKeyword e => some e
  | _ => none

structure RbMethod where
  name : String
  pos : SourcePos
  /-- `def name` in a class (an instance method, with `self`) rather than `def self.name`. -/
  isInstance : Bool := false
  /-- The Ruby file the method came from, for messages (an inherited method keeps its parent's file). -/
  sourcePath : String := ""
  params : List RbParam
  body : List RbStmt

/-- Constructor behavior is tracked separately because `Klass.new` must preserve Ruby's
`initialize`, not merely construct a record with the same apparent field types. -/
inductive RbConstructor where
  | default
  | fieldAssignments (parameters : List String) (assignments : List (String × String))
  | unsupported
  deriving Repr, Inhabited

/-- The one `module` or `class` of the Ruby file. -/
structure RbModule where
  name : String
  isClass : Bool := false
  /-- `class Child < Parent`: the parent's name, if it is a plain constant. -/
  superclass : Option String := none
  /-- Constants declared directly inside this module or class (`CONST = expr`). Evaluated lazily
  when referenced so unsupported unreferenced constants (e.g. regexes) do not block import. -/
  constants : List (String × Except String RbExpr) := []
  methods : List RbMethod
  /-- A strict summary of the class's own `initialize`; modules have no constructor. -/
  constructor : Option RbConstructor := none
  /-- Instance methods the class defines in Ruby but that were not selected for import. A class that
  overrides a parent's method with one of these must not silently get the parent's version. -/
  unimportedMethods : List String := []

end LeanRuby.RubyImport
