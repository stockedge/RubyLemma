import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import LeanRuby.CoreToRuby.Core

/-!
Table of Lean runtime functions (`Nat.add`, `List.length`, ...) that map to a dedicated Core
primitive, with the arity each primitive expects.
-/

namespace LeanRuby.Frontend

open Lean
open Lean.Compiler.LCNF
open LeanRuby.CoreToRuby

/-- Lean runtime functions that have a dedicated Core primitive, with their expected arity. -/
private def primOpTable : Std.HashMap Name (PrimOp × Nat) :=
  Std.HashMap.ofList [
    (``Nat.add, (.natAdd, 2)),
    (``Nat.sub, (.natSub, 2)),
    (``Nat.mul, (.natMul, 2)),
    (``Nat.div, (.natDiv, 2)),
    (``Nat.mod, (.natMod, 2)),
    (``Nat.pow, (.natPow, 2)),
    (``Nat.shiftRight, (.natShiftRight, 2)),
    (``Nat.shiftLeft, (.natShiftLeft, 2)),
    (``Nat.decLe, (.natLe, 2)),
    (``Nat.ble, (.natLe, 2)),
    (``Nat.decLt, (.natLt, 2)),
    (``Nat.blt, (.natLt, 2)),
    (``Nat.decEq, (.natEq, 2)),
    (``Nat.beq, (.natEq, 2)),
    (``Int.ofNat, (.intOfNat, 1)),
    (``Int.neg, (.intNeg, 1)),
    (``Int.add, (.intAdd, 2)),
    (``Int.sub, (.intSub, 2)),
    (``Int.mul, (.intMul, 2)),
    (``Int.ediv, (.intEdiv, 2)),
    (``Int.emod, (.intEmod, 2)),
    (``Int.natAbs, (.intNatAbs, 1)),
    (``Int.toNat, (.intToNat, 1)),
    (``Int.decLe, (.intLe, 2)),
    (``Int.decLt, (.intLt, 2)),
    (``Int.decEq, (.intEq, 2)),
    (``Int.repr, (.intToStr, 1)),
    (``Bool.not, (.boolNot, 1)),
    (``not, (.boolNot, 1)),
    (``Bool.and, (.boolAnd, 2)),
    (``and, (.boolAnd, 2)),
    (``Bool.or, (.boolOr, 2)),
    (``or, (.boolOr, 2)),
    (``Bool.decEq, (.boolEq, 2)),
    (``String.append, (.strAppend, 2)),
    (``String.decEq, (.strEq, 2)),
    (``String.length, (.strLen, 1)),
    (``String.utf8ByteSize, (.strByteSize, 1)),
    (``LeanRuby.CoreToRuby.rubyStringStartsWith, (.strStartsWith, 2)),
    (``LeanRuby.CoreToRuby.rubyStringEndsWith, (.strEndsWith, 2)),
    (``LeanRuby.CoreToRuby.rubyStringContains, (.strContains, 2)),
    (``LeanRuby.CoreToRuby.rubyStringBlank, (.strBlank, 1)),
    (``List.reverse, (.listReverse, 1)),
    (`List.reverse._redArg, (.listReverse, 1)),
    (``List.append, (.listAppend, 2)),
    (``List.appendTR, (.listAppend, 2)),
    (`List.appendTR._redArg, (.listAppend, 2)),
    (``List.length, (.listLen, 1)),
    (``List.lengthTR, (.listLen, 1)),
    (`List.lengthTR._redArg, (.listLen, 1)) ]

def mapPrimOp? (nm : Name) : Option (PrimOp × Nat) := primOpTable[nm]?

end LeanRuby.Frontend
