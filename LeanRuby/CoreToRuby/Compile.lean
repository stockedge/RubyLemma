import LeanRuby.CoreToRuby.RubySem
import LeanRuby.CoreToRuby.Core

/-!
# Core -> Ruby AST compiler

`compileProg` re-labels the literals and primitives of a `Core.Prog` and leaves the rest of its
structure alone (`Program.map`), plus the value embedding `compileVal`. The substantive content is
`compilePrimOp`, which picks the Ruby formula for each Lean primitive (justified by the `*_bridge`
theorems in `Proofs.lean`).
-/

namespace LeanRuby.CoreToRuby

mutual
  /-- Not injective: `Val.nat n` and `Val.int (n : Int)` both become `RVal.int n`, because Ruby has
  one `Integer` class and so the Ruby side cannot tell a `Nat` from an `Int`. Anything that must
  distinguish them (for example guards at the boundary) has to rely on static types, not on
  `compileVal` being invertible. -/
  def compileVal : Val → RVal
    | .nat n => .int (Int.ofNat n)
    | .int i => .int i
    | .bool b => .bool b
    | .string s => .str s
    | .unit => .nil
    | .list xs => .array (compileValList xs)
    | .option none => .option none
    | .option (some v) => .option (some (compileVal v))
    | .ctor tn cn fs => .data tn cn (compileValList fs)

  def compileValList : List Val → List RVal
    | [] => []
    | v :: vs => compileVal v :: compileValList vs
end

abbrev compileEnv (env : Env) : REnv := mapEnv compileVal env

def compileLit : Lit → RLit
  | .nat n => .int (Int.ofNat n)
  | .int i => .int i
  | .bool b => .bool b
  | .string s => .str s
  | .unit => .nil
  | .erased => .nil

def compilePrimOp : PrimOp → RPrim
  | .natAdd => .add
  | .natSub => .maxZeroSub
  | .natMul => .mul
  | .natDiv => .natDiv
  | .natMod => .natMod
  | .natPow => .natPow
  | .natShiftRight => .natShr
  | .natShiftLeft => .natShl
  | .natLe => .le
  | .natLt => .lt
  | .natEq => .eq
  | .intOfNat => .identity
  | .intNeg => .neg
  | .intAdd => .add
  | .intSub => .sub
  | .intMul => .mul
  | .intEdiv => .intEdiv
  | .intEmod => .intEmod
  | .intNatAbs => .intAbs
  | .intToNat => .maxZero
  | .intLe => .le
  | .intLt => .lt
  | .intEq => .eq
  | .boolNot => .boolNot
  | .boolAnd => .boolAnd
  | .boolOr => .boolOr
  | .boolEq => .eq
  | .strAppend => .strAppend
  | .strEq => .eq
  | .strLen => .strLen
  | .strByteSize => .strByteSize
  | .strStartsWith => .strStartsWith
  | .strEndsWith => .strEndsWith
  | .strContains => .strContains
  | .strDeleteSuffix => .strDeleteSuffix
  | .strBlank => .strBlank
  | .intToStr => .intToStr
  | .boolToStr => .boolToStr
  | .listNil => .arrayEmpty
  | .listCons => .arrayCons
  | .listReverse => .arrayReverse
  | .listAppend => .arrayConcat
  | .listLen => .arrayLen
  | .optNone => .optNone
  | .optSome => .optSome

abbrev compileExpr : Expr → RExpr := Term.map compileLit compilePrimOp
abbrev compileExprList : List Expr → List RExpr := Term.mapList compileLit compilePrimOp
abbrev compileArms : List (CaseArm Expr) → List (CaseArm RExpr) := Term.mapArms compileLit compilePrimOp
abbrev compileOptExpr : Option Expr → Option RExpr := Term.mapOpt compileLit compilePrimOp

def compileProg (prog : Prog) : RProgram := prog.map compileLit compilePrimOp

end LeanRuby.CoreToRuby
