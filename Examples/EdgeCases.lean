namespace Examples.EdgeCases

-- 1. Prop-valued def and type alias inside transpiled module (must be skipped cleanly)
def validPositive (n : Nat) : Prop := n > 0
abbrev TinyCount := Nat

-- 2. Recursive inductive with anonymous constructor fields + deriving BEq
inductive ExprTree where
  | lit (n : Nat)
  | add : ExprTree → ExprTree → ExprTree
  deriving Repr, BEq

def evalExprTree : ExprTree → Nat
  | .lit n => n
  | .add l r => evalExprTree l + evalExprTree r

-- 3. Constructor short name matching inductive short name
inductive Token where
  | token (code : Nat)
  | eof
  deriving Repr, BEq

def tokenCode : Token → Nat
  | .token c => c
  | .eof => 0

-- 4. Enum BEq (`getObjTagNat` lowering)
inductive Color where
  | red
  | green
  | blue
  deriving Repr, BEq

def sameColor (a b : Color) : Bool := a == b

-- 5. Structure with Prop field in the middle
structure PropMid where
  a : Nat
  h : a > 0
  b : Nat

def getPropMidB (s : PropMid) : Nat := s.b

-- 6. Unicode / subscript field names
structure Vec2 where
  x₁ : Nat
  x₂ : Nat
  deriving Repr, BEq

def vecSum (v : Vec2) : Nat := v.x₁ + v.x₂

-- 7. Reserved Ruby constant name (`Data`) + colliding short names across namespaces
structure Data where
  left : Nat
  right : Nat
  deriving Repr, BEq

def sumData (d : Data) : Nat := d.left + d.right

namespace NsA
  structure Item where
    qty : Nat
    price : Nat
    deriving Repr, BEq
end NsA

namespace NsB
  structure Item where
    weight : Nat
    tag : String
    deriving Repr, BEq
end NsB

def totalNsItems (a : NsA.Item) (b : NsB.Item) : Nat :=
  a.qty * a.price + b.weight

-- 8. Arithmetic ops: Nat.shiftRight (n / 2), shiftLeft, pow, Int.natAbs, Int.toNat
def arithShowcase (n : Nat) (i : Int) : Nat :=
  (n / 2) + (n <<< 1) + (n ^ 2) + i.natAbs + i.toNat

-- 9. @[macro_inline] declaration lowered via toMono fallback
@[macro_inline] def miOr (a b : Bool) : Bool := if a then true else b

-- 10. Tuple (Prod) swap
def swapPair (p : Nat × String) : String × Nat := (p.2, p.1)

-- 11. Tail-recursive list sum (emits `while true` loop in Ruby)
def sumListTR (xs : List Nat) (acc : Nat) : Nat :=
  match xs with
  | [] => acc
  | x :: rest => sumListTR rest (acc + x)

structure NamedFields where
  fooBar : Nat
  foo_bar : String
  deconstruct : Bool
  deconstruct_keys : Int

def incrementNamedFields (value : NamedFields) : NamedFields :=
  { value with fooBar := value.fooBar + 1 }

inductive NamedVariant where
  | values (fooBar : Nat) (foo_bar : String) (deconstruct : Bool) (deconstruct_keys : Int)
  | empty

def incrementNamedVariant : NamedVariant → NamedVariant
  | .values n label flag offset => .values (n + 1) label flag offset
  | .empty => .empty

def formatInt (i : Int) : String := Int.repr i

theorem evalExprTree_lit (n : Nat) : evalExprTree (.lit n) = n := rfl
theorem tokenCode_eof : tokenCode .eof = 0 := rfl

end Examples.EdgeCases
