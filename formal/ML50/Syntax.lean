namespace ML50

inductive DivMode where
  | floorDiv
  | truncDiv
  | binary64
  | sqlite
  deriving DecidableEq, Repr

inductive IntWidth where
  | unbounded
  | signed32
  | signed64
  | ieee754Safe
  deriving DecidableEq, Repr

inductive OverflowMode where
  | arbitrary
  | wrap
  | ubError
  | panic
  | exactBinary64
  | promoteReal
  deriving DecidableEq, Repr

inductive TruthinessMode where
  | strictBool
  | pythonic
  | rubyish
  | ecmascript
  deriving DecidableEq, Repr

structure SemanticProfile where
  id : String
  divMode : DivMode
  intWidth : IntWidth
  overflowMode : OverflowMode
  truthiness : TruthinessMode
  boolAsInt : Bool
  deriving DecidableEq, Repr

inductive Ty where
  | int
  | bool
  | str
  | option (elem : Ty)
  | list (elem : Ty)
  deriving DecidableEq, Repr

inductive Val where
  | int (n : Int)
  /-- An exact nonintegral multiple of 1/2 in the supported Number fragment. -/
  | half (numerator : Int)
  | realInt (n : Int)
  | infinity (negative : Bool)
  | nan
  | bool (b : Bool)
  | str (s : String)
  | none
  | list (xs : List Val)
  deriving BEq, Repr

inductive ErrKind where
  | typeError
  | divByZero
  | overflowUB
  | overflowPanic
  | unboundVar
  | outOfFuel
  | unsupported
  deriving DecidableEq, Repr

inductive Outcome where
  | ok (v : Val)
  | err (k : ErrKind)
  deriving BEq, Repr

inductive BinOp where
  | add | sub | mul | div | mod
  | eq | lt | le
  | and | or
  deriving DecidableEq, Repr

inductive Expr where
  | lit (v : Val)
  | var (name : String)
  | neg (e : Expr)
  | not (e : Expr)
  | bin (op : BinOp) (lhs rhs : Expr)
  | ite (cond thn els : Expr)
  | letIn (name : String) (val body : Expr)
  deriving BEq, Repr

abbrev Env := List (String × Val)

end ML50
