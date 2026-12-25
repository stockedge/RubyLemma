import LeanRuby.CoreToRuby.Semantics

/-!
# Ruby subset AST

The target of `compileProg`. It is the shared expression language (`Syntax.lean`) instantiated with
Ruby's literals (`RLit`), primitives (`RPrim`) and values (`RVal`), so `compileProg_sound` is a
statement about two instances of one skeleton that differ in primitives and value representation,
not about two copies of the skeleton.

`RExpr` constructors are spelled in Ruby terms (`send`, `dataNew`, `caseIn`, ...) for the printer in
`LeanRuby.Emit`; they are `@[match_pattern]` aliases for the shared `Term` constructors, not new
syntax.

`RVal.int` stands for both `Val.nat` and `Val.int` because Ruby has a single `Integer` class; the
`Nat`-ness of a value is recovered only from the static types and the runtime boundary guards.
-/

namespace LeanRuby.CoreToRuby

inductive RVal where
  | int (i : Int)
  | bool (b : Bool)
  | str (s : String)
  | nil
  | array (xs : List RVal)
  | option (o : Option RVal)
  | data (typeName ctorName : String) (fields : List RVal)
  deriving Repr, BEq

inductive RLit where
  | int (i : Int)
  | bool (b : Bool)
  | str (s : String)
  | nil
  deriving Repr, BEq, DecidableEq

inductive RPrim where
  | intLit (i : Int)
  | boolLit (b : Bool)
  | strLit (s : String)
  | nilLit
  | add
  | sub
  | mul
  | neg
  | maxZeroSub       -- [a - b, 0].max (Lean Nat saturating subtraction)
  | natDiv           -- b == 0 ? 0 : a / b
  | natMod           -- b == 0 ? a : a % b
  | natPow           -- a ** b (for b >= 0)
  | natShr           -- a >> b (for a >= 0, b >= 0)
  | natShl           -- a << b (for b >= 0)
  | intEdiv          -- b == 0 ? 0 : (b > 0 ? a / b : -(a / (-b)))
  | intEmod          -- b == 0 ? a : a % b.abs
  | intAbs           -- a.abs
  | maxZero          -- [a, 0].max
  | le
  | lt
  | eq
  | boolNot
  | boolAnd
  | boolOr
  | strAppend
  | strLen
  | strByteSize
  | strStartsWith
  | strEndsWith
  | strContains
  | strDeleteSuffix
  | strBlank
  | intToStr
  | boolToStr
  | arrayEmpty
  | arrayCons
  | arrayReverse
  | arrayConcat
  | arrayLen
  | optNone
  | optSome
  | identity
  deriving Repr, BEq, DecidableEq

abbrev RExpr := Term RLit RPrim
abbrev RMethod := Definition RLit RPrim
abbrev RProgram := Program RLit RPrim

@[match_pattern] def RExpr.litInt (i : Int) : RExpr := .lit (.int i)
@[match_pattern] def RExpr.litBool (b : Bool) : RExpr := .lit (.bool b)
@[match_pattern] def RExpr.litStr (s : String) : RExpr := .lit (.str s)
@[match_pattern] def RExpr.litNil : RExpr := .lit .nil
@[match_pattern] def RExpr.raiseUnreach : RExpr := .unreach
@[match_pattern] def RExpr.dataNew (typeName ctorName : String) (args : List RExpr) : RExpr :=
  .ctor typeName ctorName args
@[match_pattern] def RExpr.dataField (idx : Nat) (recv : RExpr) : RExpr := .proj idx recv
@[match_pattern] def RExpr.localAssign (name : String) (rhs body : RExpr) : RExpr :=
  .letE name rhs body
@[match_pattern] def RExpr.caseIn (discr : RExpr) (arms : List (CaseArm RExpr))
    (default? : Option RExpr) : RExpr :=
  .cases discr arms default?
@[match_pattern] def RExpr.send (fn : String) (args : List RExpr) : RExpr := .call fn args

/-- Ruby spelling of the shared `Program.decls`, for the printer. -/
abbrev RProgram.methods (prog : RProgram) : List RMethod := prog.decls

end LeanRuby.CoreToRuby
