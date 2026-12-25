import LeanRuby.CoreToRuby.Compile
import LeanRuby.RubyImport.Surface
import LeanRuby.RubyImport.Rbs

/-!
# Typing and lifting the Ruby subset to Core IR

`liftModule` turns an `RbModule` (plus its RBS signatures) into a `Core.Prog`. While elaborating,
every expression is built twice, by two separate tables:

* `core`: the Lean reading, with Lean's primitives (`intAdd`, `intLe`, `strAppend`, ...);
* `ruby`: the Ruby reading, with the Ruby operations the source actually performs (`+`, `<=`, ...).

`liftModule` then checks `compileProg core = reading` (translation validation). Together with
`compileProg_sound` this gives: if Lean evaluates the lifted program to `v`, the Ruby reading
evaluates to `compileVal v` (`LiftProofs.lean`). The two tables are proved to agree in
`LiftProofs.lean`, so the runtime check can only fail on an elaboration bug, never on a table
mismatch.

What is *not* proved: that the Ruby reading is what MRI does for the original source. That rests
on `RubySem.lean` modelling `Integer`, `true/false` and `String` operations faithfully, and is
exercised by the differential test (`test/import_ruby_test.rb`) against real Ruby.
-/

namespace LeanRuby.RubyImport

open LeanRuby.CoreToRuby

partial def tyName : Ty → String
  | .int => "Integer"
  | .bool => "bool"
  | .string => "String"
  | .nat => "Nat"
  | .unit => "nil"
  | .list element => s!"Array[{tyName element}]"
  | .option inner => s!"{tyName inner}?"
  | .prod .. => "Prod"
  | .adt name => name

/-- How a Ruby operator maps onto one primitive: `swap` exchanges the operands (`a > b` is
`b < a`), `negate` wraps the result in `!` (`a != b` is `!(a == b)`). -/
structure PrimPlan (P : Type) where
  prim : P
  swap : Bool := false
  negate : Bool := false
  deriving BEq

def PrimPlan.map {P Q : Type} (f : P → Q) (plan : PrimPlan P) : PrimPlan Q :=
  { prim := f plan.prim, swap := plan.swap, negate := plan.negate }

def PrimPlan.build {P T : Type} (plan : PrimPlan P) (mkPrim : P → List T → T) (mkNot : T → T)
    (lhs rhs : T) : T :=
  let applied := mkPrim plan.prim (if plan.swap then [rhs, lhs] else [lhs, rhs])
  if plan.negate then mkNot applied else applied

/-- The binary operators of the subset, by Ruby token. -/
inductive BinaryOp where
  | add | sub | mul | lt | le | gt | ge | eq | ne
  deriving Repr, BEq, DecidableEq

def BinaryOp.ofToken? : String → Option BinaryOp
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | "<" => some .lt
  | "<=" => some .le
  | ">" => some .gt
  | ">=" => some .ge
  | "==" => some .eq
  | "!=" => some .ne
  | _ => none

def BinaryOp.token : BinaryOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .lt => "<" | .le => "<="
  | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="

def BinaryOp.resultTy (op : BinaryOp) (operandTy : Ty) : Ty :=
  match op with
  | .add | .sub | .mul => operandTy
  | .lt | .le | .gt | .ge | .eq | .ne => .bool

/-- Lean's primitive for `lhs op rhs` at operand type `operandTy`, or `none` if Ruby's operator
has no counterpart there (`bool + bool`, `String < String`). -/
def leanBinary? (op : BinaryOp) : Ty → Option (PrimPlan PrimOp)
  | .int =>
    some <| match op with
      | .add => { prim := .intAdd }
      | .sub => { prim := .intSub }
      | .mul => { prim := .intMul }
      | .lt => { prim := .intLt }
      | .le => { prim := .intLe }
      | .gt => { prim := .intLt, swap := true }
      | .ge => { prim := .intLe, swap := true }
      | .eq => { prim := .intEq }
      | .ne => { prim := .intEq, negate := true }
  | .string =>
    match op with
    | .add => some { prim := .strAppend }
    | .eq => some { prim := .strEq }
    | .ne => some { prim := .strEq, negate := true }
    | _ => none
  | .bool =>
    match op with
    | .eq => some { prim := .boolEq }
    | .ne => some { prim := .boolEq, negate := true }
    | _ => none
  | _ => none

/-- The same operator as Ruby spells it: one `Integer` operation for `Nat` and `Int` alike. Written
separately from `leanBinary?` on purpose; `LiftProofs.lean` proves the two agree. -/
def rubyBinary? (op : BinaryOp) : Ty → Option (PrimPlan RPrim)
  | .int =>
    some <| match op with
      | .add => { prim := .add }
      | .sub => { prim := .sub }
      | .mul => { prim := .mul }
      | .lt => { prim := .lt }
      | .le => { prim := .le }
      | .gt => { prim := .lt, swap := true }
      | .ge => { prim := .le, swap := true }
      | .eq => { prim := .eq }
      | .ne => { prim := .eq, negate := true }
  | .string =>
    match op with
    | .add => some { prim := .strAppend }
    | .eq => some { prim := .eq }
    | .ne => some { prim := .eq, negate := true }
    | _ => none
  | .bool =>
    match op with
    | .eq => some { prim := .eq }
    | .ne => some { prim := .eq, negate := true }
    | _ => none
  | _ => none

/-- Methods with one receiver and no arguments. -/
inductive UnaryOp where
  | neg       -- -x
  | not       -- !x
  | abs       -- x.abs
  | size      -- s.size, s.length (characters)
  | bytesize  -- s.bytesize
  deriving Repr, BEq, DecidableEq

def UnaryOp.ofName? : String → Option UnaryOp
  | "-@" => some .neg
  | "!" => some .not
  | "abs" => some .abs
  | "size" | "length" => some .size
  | "bytesize" => some .bytesize
  | _ => none

/-- Operand type and result type. -/
def UnaryOp.signature : UnaryOp → Ty × Ty
  | .neg | .abs => (.int, .int)
  | .not => (.bool, .bool)
  | .size | .bytesize => (.string, .int)

/-- `String#size` counts characters and Lean's `String.length` counts Unicode scalar values, which
agree for valid UTF-8. The result is a `Nat` in Lean, so it is converted with `Int.ofNat`. -/
def leanUnary : UnaryOp → Expr → Expr
  | .neg, x => .prim .intNeg [x]
  | .not, x => .prim .boolNot [x]
  | .abs, x => .prim .intOfNat [.prim .intNatAbs [x]]
  | .size, x => .prim .intOfNat [.prim .strLen [x]]
  | .bytesize, x => .prim .intOfNat [.prim .strByteSize [x]]

def rubyUnary : UnaryOp → RExpr → RExpr
  | .neg, x => .prim .neg [x]
  | .not, x => .prim .boolNot [x]
  | .abs, x => .prim .identity [.prim .intAbs [x]]
  | .size, x => .prim .identity [.prim .strLen [x]]
  | .bytesize, x => .prim .identity [.prim .strByteSize [x]]

/-- Division and remainder by a positive literal. For `b > 0` Ruby's floor division and modulo are
Lean's Euclidean `Int.ediv` / `Int.emod`; for `b < 0` they differ, and for a variable divisor Ruby
raises `ZeroDivisionError` where Lean returns 0. Only the exact case is accepted. -/
inductive DivisionOp where
  | div | mod
  deriving Repr, BEq, DecidableEq

def DivisionOp.ofToken? : String → Option DivisionOp
  | "/" => some .div
  | "%" => some .mod
  | _ => none

def DivisionOp.leanPrim : DivisionOp → PrimOp
  | .div => .intEdiv
  | .mod => .intEmod

def DivisionOp.rubyPrim : DivisionOp → RPrim
  | .div => .intEdiv
  | .mod => .intEmod

/-- Parity predicates (`even?`, `odd?`) via Euclidean remainder modulo 2 (`Int.emod x 2 = 0/1`),
which agrees with Ruby's `Integer#even?` / `Integer#odd?` for all integers (positive, zero, negative). -/
inductive IntParityOp where
  | even | odd
  deriving Repr, BEq, DecidableEq

def IntParityOp.ofName? : String → Option IntParityOp
  | "even?" => some .even
  | "odd?" => some .odd
  | _ => none

def IntParityOp.remainder : IntParityOp → Int
  | .even => 0
  | .odd => 1

def leanIntParity (op : IntParityOp) (x : Expr) : Expr :=
  .prim .intEq [.prim DivisionOp.mod.leanPrim [x, .lit (.int 2)], .lit (.int op.remainder)]

def rubyIntParity (op : IntParityOp) (x : RExpr) : RExpr :=
  .prim .eq [.prim DivisionOp.mod.rubyPrim [x, .lit (.int 2)], .lit (.int op.remainder)]

/-- String binary predicates returning Bool (`start_with?`, `end_with?`, `include?`). -/
inductive StringPredOp where
  | startsWith | endsWith | contains
  deriving Repr, BEq, DecidableEq

def StringPredOp.ofName? : String → Option StringPredOp
  | "start_with?" => some .startsWith
  | "end_with?" => some .endsWith
  | "include?" => some .contains
  | _ => none

def StringPredOp.leanPrim : StringPredOp → PrimOp
  | .startsWith => .strStartsWith
  | .endsWith => .strEndsWith
  | .contains => .strContains

def StringPredOp.rubyPrim : StringPredOp → RPrim
  | .startsWith => .strStartsWith
  | .endsWith => .strEndsWith
  | .contains => .strContains

/-- Conversions to String via `to_s`. -/
inductive ToStrOp where
  | int | bool
  deriving Repr, BEq, DecidableEq

def ToStrOp.ofTy? : Ty → Option ToStrOp
  | .int => some .int
  | .bool => some .bool
  | _ => none

def ToStrOp.leanPrim : ToStrOp → PrimOp
  | .int => .intToStr
  | .bool => .boolToStr

def ToStrOp.rubyPrim : ToStrOp → RPrim
  | .int => .intToStr
  | .bool => .boolToStr

/-- Polymorphic list unary operations (`reverse`). -/
inductive ListUnaryOp where
  | reverse
  deriving Repr, BEq, DecidableEq

def ListUnaryOp.leanPrim : ListUnaryOp → PrimOp
  | .reverse => .listReverse

def ListUnaryOp.rubyPrim : ListUnaryOp → RPrim
  | .reverse => .arrayReverse

/-- Core and Ruby spellings of one expression, built side by side. -/
structure Elaborated where
  ty : Ty
  core : Expr
  ruby : RExpr

instance : Inhabited Elaborated := ⟨⟨.unit, .unreach, .unreach⟩⟩

end LeanRuby.RubyImport
