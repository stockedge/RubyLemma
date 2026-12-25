import LeanRuby.CoreToRuby.RubyAST
import LeanRuby.CoreToRuby.Core

/-!
# Operational semantics of the Ruby subset

`evalRuby` is a model of how the generated Ruby behaves, written for this project. It is not
checked against MRI by proof; the differential test (`test/differential_test.rb`) samples real Ruby
against it. Fuel plays the same role as in `evalCore`.

The evaluator skeleton is `Semantics.eval` (`Semantics.lean`), the same one `evalCore` uses; this
file only supplies what is Ruby-specific: `evalRPrim`, `RVal.view` and `RVal.data`.
-/

namespace LeanRuby.CoreToRuby

abbrev REnv := List (String × RVal)

/-- Integer division/modulo below use `Int.fdiv`/`Int.fmod` on purpose: Ruby's `Integer#/` and
`Integer#%` floor toward negative infinity, whereas Lean's `Int./` is Euclidean. The `*_bridge`
theorems in `Proofs.lean` show the compiled formulas agree with Lean's operators. -/
def evalRPrim (op : RPrim) (args : List RVal) : Except String RVal :=
  match op, args with
  | .intLit i, [] => .ok (.int i)
  | .boolLit b, [] => .ok (.bool b)
  | .strLit s, [] => .ok (.str s)
  | .nilLit, [] => .ok .nil
  | .add, [.int a, .int b] => .ok (.int (a + b))
  | .sub, [.int a, .int b] => .ok (.int (a - b))
  | .mul, [.int a, .int b] => .ok (.int (a * b))
  | .neg, [.int a] => .ok (.int (-a))
  | .maxZeroSub, [.int a, .int b] => .ok (.int (max (a - b) 0))
  | .natDiv, [.int a, .int b] =>
    .ok (.int (if b == 0 then 0 else Int.fdiv a b))
  | .natMod, [.int a, .int b] =>
    .ok (.int (if b == 0 then a else Int.fmod a b))
  | .natPow, [.int a, .int b] =>
    .ok (.int (if b < 0 then 0 else a ^ b.toNat))
  | .natShr, [.int a, .int b] =>
    .ok (.int (if b < 0 then a * Int.ofNat (2 ^ (-b).toNat) else Int.fdiv a (Int.ofNat (2 ^ b.toNat))))
  | .natShl, [.int a, .int b] =>
    .ok (.int (if b < 0 then Int.fdiv a (Int.ofNat (2 ^ (-b).toNat)) else a * Int.ofNat (2 ^ b.toNat)))
  | .intEdiv, [.int a, .int b] =>
    .ok (.int (if b == 0 then 0 else if b > 0 then Int.fdiv a b else -(Int.fdiv a (-b))))
  | .intEmod, [.int a, .int b] =>
    .ok (.int (if b == 0 then a else Int.fmod a (Int.ofNat b.natAbs)))
  | .intAbs, [.int a] =>
    .ok (.int (if a < 0 then -a else a))
  | .maxZero, [.int a] =>
    .ok (.int (max a 0))
  | .le, [.int a, .int b] => .ok (.bool (decide (a ≤ b)))
  | .lt, [.int a, .int b] => .ok (.bool (decide (a < b)))
  | .eq, [.int a, .int b] => .ok (.bool (decide (a = b)))
  | .eq, [.bool a, .bool b] => .ok (.bool (a == b))
  | .eq, [.str a, .str b] => .ok (.bool (a == b))
  | .boolNot, [.bool a] => .ok (.bool (!a))
  | .boolAnd, [.bool a, .bool b] => .ok (.bool (a && b))
  | .boolOr, [.bool a, .bool b] => .ok (.bool (a || b))
  | .strAppend, [.str a, .str b] => .ok (.str (a ++ b))
  | .strLen, [.str a] => .ok (.int (Int.ofNat a.length))
  | .strByteSize, [.str a] => .ok (.int (Int.ofNat a.utf8ByteSize))
  | .strStartsWith, [.str a, .str b] => .ok (.bool (a.startsWith b))
  | .strEndsWith, [.str a, .str b] => .ok (.bool (a.endsWith b))
  | .strContains, [.str a, .str b] => .ok (.bool (a.contains b))
  | .strDeleteSuffix, [.str a, .str b] =>
    .ok (.str (if a.endsWith b then (a.dropEnd b.length).toString else a))
  | .strBlank, [.str s] => .ok (.bool (rubyStringBlank s))
  | .intToStr, [.int a] => .ok (.str (Int.repr a))
  | .boolToStr, [.bool a] => .ok (.str (if a then "true" else "false"))
  | .arrayEmpty, [] => .ok (.array [])
  | .arrayCons, [h, .array t] => .ok (.array (h :: t))
  | .arrayReverse, [.array xs] => .ok (.array xs.reverse)
  | .arrayConcat, [.array xs, .array ys] => .ok (.array (xs ++ ys))
  | .arrayLen, [.array xs] => .ok (.int (Int.ofNat xs.length))
  | .optNone, [] => .ok (.option none)
  | .optSome, [v] => .ok (.option (some v))
  | .identity, [v] => .ok v
  | _, _ => .error s!"Ruby prim mismatch for {repr op}"

def evalRLit : RLit → RVal
  | .int i => .int i
  | .bool b => .bool b
  | .str s => .str s
  | .nil => .nil

def RVal.view : RVal → ValueView RVal
  | .int _ | .str _ => .scalar
  | .bool b => .bool b
  | .nil => .unit
  | .array [] => .listNil
  | .array (h :: t) => .listCons h (.array t)
  | .option none => .optNone
  | .option (some x) => .optSome x
  | .data _ cn fs => .adt cn fs

def rubySemantics : Semantics RLit RPrim RVal where
  litValue := evalRLit
  evalPrim := evalRPrim
  view := RVal.view
  ofCtor := RVal.data

abbrev evalRuby (prog : RProgram) (fuel : Nat) (env : REnv) (e : RExpr) : Except String RVal :=
  rubySemantics.eval prog fuel env e

abbrev evalRubyList (prog : RProgram) (fuel : Nat) (env : REnv) (es : List RExpr) :
    Except String (List RVal) :=
  rubySemantics.evalList prog fuel env es

abbrev evalRubyCases (prog : RProgram) (fuel : Nat) (env : REnv) (dv : RVal)
    (arms : List (CaseArm RExpr)) (default? : Option RExpr) : Except String RVal :=
  rubySemantics.evalCases prog fuel env dv arms default?

end LeanRuby.CoreToRuby
