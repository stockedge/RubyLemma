import LeanRuby.CoreToRuby.Semantics

/-!
# Core IR

The first-order IR that the LCNF frontend (`LeanRuby.Frontend.LCNFLower`) produces, together with a
fuel-bounded evaluator `evalCore`. `evalCore` is a hand-written model of Lean's semantics for the
supported subset; no theorem relates it to Lean's own evaluation, so `Examples.*` theorems are
about Lean functions and are not transferred to `evalCore` results by any proof.

Core is the shared expression language (`Syntax.lean`) instantiated with Lean's literals (`Lit`),
primitives (`PrimOp`) and values (`Val`). The evaluator skeleton is `Semantics.eval`
(`Semantics.lean`); this file only supplies what is Lean-specific: `evalLit`, `evalPrim`, `Val.view`
and `Val.ctor`. `LeanRuby.CoreToRuby.RubyAST` / `RubySem` do the same for Ruby, and `Compile.lean`
maps one instance to the other.

Adding a primitive: see "Adding a primitive operation" in CONTRIBUTING.md.
-/

namespace LeanRuby.CoreToRuby

/-- Unicode codepoints matched by Ruby's POSIX `[[:space:]]` in UTF-8. ActiveSupport's
`String#blank?` uses this class, including line separators and ideographic space. -/
def rubyWhitespaceCodepoint (n : Nat) : Bool :=
  (9 ≤ n && n ≤ 13) || n == 32 || n == 133 || n == 160 || n == 5760 ||
    (8192 ≤ n && n ≤ 8202) || n == 8232 || n == 8233 || n == 8239 || n == 8287 || n == 12288

def rubyStringBlank (s : String) : Bool :=
  s.toList.all (fun c => rubyWhitespaceCodepoint c.toNat)

def rubyStringStartsWith (hay needle : String) : Bool := hay.startsWith needle

def rubyStringEndsWith (hay needle : String) : Bool := hay.endsWith needle

def rubyStringContains (hay needle : String) : Bool := hay.contains needle

inductive Lit where
  | nat (n : Nat)
  | int (i : Int)
  | bool (b : Bool)
  | string (s : String)
  | unit
  /-- Placeholder for an erased proof or type argument; evaluates to the same value as `unit`. -/
  | erased
  deriving Repr, BEq, DecidableEq

inductive PrimOp where
  | natAdd | natSub | natMul | natDiv | natMod | natPow | natShiftRight | natShiftLeft
  | natLe | natLt | natEq
  | intOfNat | intNeg | intAdd | intSub | intMul | intEdiv | intEmod
  | intNatAbs | intToNat
  | intLe | intLt | intEq
  | boolNot | boolAnd | boolOr | boolEq
  | strAppend | strEq | strLen | strByteSize | strStartsWith | strEndsWith | strContains | strDeleteSuffix | strBlank
  | intToStr | boolToStr
  | listNil | listCons | listReverse | listAppend | listLen
  | optNone | optSome
  deriving Repr, BEq, DecidableEq

inductive Val where
  | nat (n : Nat)
  | int (i : Int)
  | bool (b : Bool)
  | string (s : String)
  | unit
  | list (xs : List Val)
  | option (o : Option Val)
  | ctor (typeName ctorName : String) (fields : List Val)
  deriving Repr, BEq

abbrev Expr := Term Lit PrimOp
abbrev Decl := Definition Lit PrimOp
abbrev Prog := Program Lit PrimOp
abbrev Env := List (String × Val)

@[match_pattern] def Expr.erased : Expr := .lit .erased

def evalLit : Lit → Val
  | .nat n => .nat n
  | .int i => .int i
  | .bool b => .bool b
  | .string s => .string s
  | .unit => .unit
  | .erased => .unit

def evalPrim (op : PrimOp) (args : List Val) : Except String Val :=
  match op, args with
  | .natAdd, [.nat a, .nat b] => .ok (.nat (a + b))
  | .natSub, [.nat a, .nat b] => .ok (.nat (a - b))
  | .natMul, [.nat a, .nat b] => .ok (.nat (a * b))
  | .natDiv, [.nat a, .nat b] => .ok (.nat (a / b))
  | .natMod, [.nat a, .nat b] => .ok (.nat (a % b))
  | .natPow, [.nat a, .nat b] => .ok (.nat (a ^ b))
  | .natShiftRight, [.nat a, .nat b] => .ok (.nat (a >>> b))
  | .natShiftLeft, [.nat a, .nat b] => .ok (.nat (a <<< b))
  | .natLe, [.nat a, .nat b] => .ok (.bool (decide (a ≤ b)))
  | .natLt, [.nat a, .nat b] => .ok (.bool (decide (a < b)))
  | .natEq, [.nat a, .nat b] => .ok (.bool (decide (a = b)))
  | .intOfNat, [.nat a] => .ok (.int (Int.ofNat a))
  | .intNeg, [.int a] => .ok (.int (-a))
  | .intAdd, [.int a, .int b] => .ok (.int (a + b))
  | .intSub, [.int a, .int b] => .ok (.int (a - b))
  | .intMul, [.int a, .int b] => .ok (.int (a * b))
  | .intEdiv, [.int a, .int b] => .ok (.int (Int.ediv a b))
  | .intEmod, [.int a, .int b] => .ok (.int (Int.emod a b))
  | .intNatAbs, [.int a] => .ok (.nat a.natAbs)
  | .intToNat, [.int a] => .ok (.nat a.toNat)
  | .intLe, [.int a, .int b] => .ok (.bool (decide (a ≤ b)))
  | .intLt, [.int a, .int b] => .ok (.bool (decide (a < b)))
  | .intEq, [.int a, .int b] => .ok (.bool (decide (a = b)))
  | .boolNot, [.bool a] => .ok (.bool (!a))
  | .boolAnd, [.bool a, .bool b] => .ok (.bool (a && b))
  | .boolOr, [.bool a, .bool b] => .ok (.bool (a || b))
  | .boolEq, [.bool a, .bool b] => .ok (.bool (a == b))
  | .strAppend, [.string a, .string b] => .ok (.string (a ++ b))
  | .strEq, [.string a, .string b] => .ok (.bool (a == b))
  | .strLen, [.string a] => .ok (.nat a.length)
  | .strByteSize, [.string a] => .ok (.nat a.utf8ByteSize)
  | .strStartsWith, [.string a, .string b] => .ok (.bool (a.startsWith b))
  | .strEndsWith, [.string a, .string b] => .ok (.bool (a.endsWith b))
  | .strContains, [.string a, .string b] => .ok (.bool (a.contains b))
  | .strDeleteSuffix, [.string a, .string b] =>
    .ok (.string (if a.endsWith b then (a.dropEnd b.length).toString else a))
  | .strBlank, [.string s] => .ok (.bool (rubyStringBlank s))
  | .intToStr, [.int a] => .ok (.string (Int.repr a))
  | .boolToStr, [.bool a] => .ok (.string (if a then "true" else "false"))
  | .listNil, [] => .ok (.list [])
  | .listCons, [h, .list t] => .ok (.list (h :: t))
  | .listReverse, [.list xs] => .ok (.list xs.reverse)
  | .listAppend, [.list xs, .list ys] => .ok (.list (xs ++ ys))
  | .listLen, [.list xs] => .ok (.nat xs.length)
  | .optNone, [] => .ok (.option none)
  | .optSome, [v] => .ok (.option (some v))
  | _, _ => .error s!"primitive op type/arity mismatch for {repr op}"

def Val.view : Val → ValueView Val
  | .nat _ | .int _ | .string _ => .scalar
  | .bool b => .bool b
  | .unit => .unit
  | .list [] => .listNil
  | .list (h :: t) => .listCons h (.list t)
  | .option none => .optNone
  | .option (some x) => .optSome x
  | .ctor _ cn fs => .adt cn fs

def coreSemantics : Semantics Lit PrimOp Val where
  litValue := evalLit
  evalPrim := evalPrim
  view := Val.view
  ofCtor := Val.ctor

abbrev evalCore (prog : Prog) (fuel : Nat) (env : Env) (e : Expr) : Except String Val :=
  coreSemantics.eval prog fuel env e

abbrev evalList (prog : Prog) (fuel : Nat) (env : Env) (es : List Expr) : Except String (List Val) :=
  coreSemantics.evalList prog fuel env es

abbrev evalCases (prog : Prog) (fuel : Nat) (env : Env) (dv : Val)
    (arms : List (CaseArm Expr)) (default? : Option Expr) : Except String Val :=
  coreSemantics.evalCases prog fuel env dv arms default?

end LeanRuby.CoreToRuby
