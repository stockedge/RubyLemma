namespace Examples.NameCollisions

/-- Regression: `end` and `endVal` both map to `end_val`; `hash`/`inspect`/`to_h` shadow Data methods. -/
structure Span where
  «end» : Nat
  endVal : Nat
  fooBar : Nat
  foo_bar : Nat
  hash : String
  inspect : Nat
  toH : Nat
  deriving BEq

def spanTotal (s : Span) : Nat := s.«end» + s.endVal + s.fooBar + s.foo_bar + s.inspect + s.toH

def spanHash (s : Span) : String := s.hash

def mkSpan (a b : Nat) (h : String) : Span :=
  { «end» := a, endVal := b, fooBar := 1, foo_bar := 2, hash := h, inspect := 3, toH := 4 }

/-- Regression: exported wrappers named like Object/Module/Kernel methods. -/
def method (n : Nat) : Nat := n + 1
def format (n : Nat) : Nat := n + 2
def select (n : Nat) : Nat := n + 3
def puts (n : Nat) : Nat := n + 4
def «private» (n : Nat) : Nat := n + 5
def «include» (n : Nat) : Nat := n + 6
def test (n : Nat) : Nat := n + 7
def «initialize» (n : Nat) : Nat := n + 8
def then' (n : Nat) : Nat := n + 9
def tap (n : Nat) : Nat := n + 10
def define_method (n : Nat) : Nat := n + 11
def instance_variable_get (n : Nat) : Nat := n + 12

def bump (items : List Nat) : List Nat := items.map (· + 1)
def keepEven (items : List Nat) : List Nat := items.filter (fun x => x % 2 == 0)
def countUp (n : Nat) : List Nat := List.range n
def bigPow (a b : Nat) : Nat := a ^ b
def bigShl (a b : Nat) : Nat := a <<< b

end Examples.NameCollisions
