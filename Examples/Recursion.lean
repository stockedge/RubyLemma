namespace Examples.Recursion

/-- Regression: LCNF turns the `some` branch into a join point helper that calls back into
`optLoop`; this must still become a loop, not Ruby stack recursion. -/
def optLoop (n : Nat) (acc : Option Nat) : Option Nat :=
  match n with
  | 0 => acc
  | k + 1 => optLoop k (some (acc.getD 0 + 1))

mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n
  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

def sumList (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => x + sumList rest

inductive Tree where
  | leaf : Nat → Tree
  | node : Tree → Tree → Tree
  deriving BEq

def Tree.sum : Tree → Nat
  | .leaf n => n
  | .node l r => l.sum + r.sum

def leftSpine (depth : Nat) (t : Tree) : Tree :=
  match depth with
  | 0 => t
  | d + 1 => leftSpine d (.node t (.leaf 1))

def treeSum (t : Tree) : Nat := t.sum

/-- The accumulator is consed onto and returned as is: the printed loop may build it in place. -/
def revOnto (xs acc : List Nat) : List Nat :=
  match xs with
  | [] => acc
  | x :: rest => revOnto rest (x :: acc)

/-- The accumulator is also stored in `seen`, so consing in place would corrupt earlier entries. -/
def collectPrefixes (xs acc : List Nat) (seen : List (List Nat)) : List (List Nat) :=
  match xs with
  | [] => acc :: seen
  | x :: rest => collectPrefixes rest (x :: acc) (acc :: seen)

/-- The two accumulators swap roles every iteration, so neither can be consed onto in place. -/
def zigzag (xs a b : List Nat) : List Nat × List Nat :=
  match xs with
  | [] => (a, b)
  | x :: rest => zigzag rest b (x :: a)

end Examples.Recursion
