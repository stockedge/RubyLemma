/-!
# ML50-17 Logic/Functional IR: higher order, laziness, and logic search

Bounded model for #102.  It contains:

* a de Bruijn lambda calculus with call-by-value and call-by-name evaluators;
* an explicit capture-avoidance fixture (naive substitution captures, the
  shifted substitution does not);
* a first-order logic subset with occurs-checked unification, clause-order
  preserving depth-first search, and a distinction between "no solutions" and
  "resource exhausted" (bottom/divergence);
* an explicit lowering contract: lazy source to eager target is rejected unless
  thunks are modelled.

No claim is made about GHC or SWI-Prolog here.  Those toolchains are probed by
the Ruby evidence runner; when absent the native differential is recorded as
`blocked`, not as verified.
-/

namespace ML50IR.Functional

/-! ## Lambda calculus (de Bruijn) -/

inductive Term where
  | var (index : Nat)
  | lit (value : Nat)
  | lam (body : Term)
  | app (fn arg : Term)
  | add (left right : Term)
  | if0 (cond thenBranch elseBranch : Term)
  deriving Repr, BEq

/-- Shift free variables at or above `cutoff` by `delta`. -/
def shift (delta cutoff : Nat) : Term -> Term
  | .var n => if n < cutoff then .var n else .var (n + delta)
  | .lit n => .lit n
  | .lam body => .lam (shift delta (cutoff + 1) body)
  | .app f a => .app (shift delta cutoff f) (shift delta cutoff a)
  | .add a b => .add (shift delta cutoff a) (shift delta cutoff b)
  | .if0 c t e => .if0 (shift delta cutoff c) (shift delta cutoff t) (shift delta cutoff e)

/-- Capture-avoiding substitution of `index` by `s`. -/
def subst (index : Nat) (s : Term) : Term -> Term
  | .var n => if n = index then s else .var n
  | .lit n => .lit n
  | .lam body => .lam (subst (index + 1) (shift 1 0 s) body)
  | .app f a => .app (subst index s f) (subst index s a)
  | .add a b => .add (subst index s a) (subst index s b)
  | .if0 c t e => .if0 (subst index s c) (subst index s t) (subst index s e)

/-- Deliberately naive substitution: it increments the index but never shifts
the substituted term.  Used only to exhibit the capture bug. -/
def naiveSubst (index : Nat) (s : Term) : Term -> Term
  | .var n => if n = index then s else .var n
  | .lit n => .lit n
  | .lam body => .lam (naiveSubst (index + 1) s body)
  | .app f a => .app (naiveSubst index s f) (naiveSubst index s a)
  | .add a b => .add (naiveSubst index s a) (naiveSubst index s b)
  | .if0 c t e => .if0 (naiveSubst index s c) (naiveSubst index s t) (naiveSubst index s e)

/-- Call-by-value, fuel bounded.  `none` means stuck or out of fuel. -/
def evalCBV (fuel : Nat) (t : Term) : Option Term :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match t with
    | .lit n => some (.lit n)
    | .var _ => none
    | .lam body => some (.lam body)
    | .app f a =>
      match evalCBV fuel f with
      | some (.lam body) =>
        match evalCBV fuel a with
        | some av => evalCBV fuel (subst 0 av body)
        | none => none
      | _ => none
    | .add a b =>
      match evalCBV fuel a, evalCBV fuel b with
      | some (.lit x), some (.lit y) => some (.lit (x + y))
      | _, _ => none
    | .if0 c t e =>
      match evalCBV fuel c with
      | some (.lit n) => if n = 0 then evalCBV fuel t else evalCBV fuel e
      | _ => none

/-- Call-by-name, fuel bounded.  Arguments are substituted unevaluated. -/
def evalCBN (fuel : Nat) (t : Term) : Option Term :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match t with
    | .lit n => some (.lit n)
    | .var _ => none
    | .lam body => some (.lam body)
    | .app f a =>
      match evalCBN fuel f with
      | some (.lam body) => evalCBN fuel (subst 0 a body)
      | _ => none
    | .add a b =>
      match evalCBN fuel a, evalCBN fuel b with
      | some (.lit x), some (.lit y) => some (.lit (x + y))
      | _, _ => none
    | .if0 c t e =>
      match evalCBN fuel c with
      | some (.lit n) => if n = 0 then evalCBN fuel t else evalCBN fuel e
      | _ => none

def omega : Term :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

def constSecond : Term := .lam (.lam (.var 0))

/-- `(lambda x. lambda y. y) Omega 1`: terminates under call-by-name, diverges
under call-by-value.  This is the eager-mislowering fixture. -/
def strategyTerm : Term := .app (.app constSecond omega) (.lit 1)

def isLit1 : Option Term -> Bool
  | some (.lit 1) => true
  | _ => false

def strategyDistinguishes : Bool :=
  isLit1 (evalCBN 20 strategyTerm) && (evalCBV 20 strategyTerm).isNone

/-- The capture fixture: under two binders the free variable is index 2.
The shifted substitution keeps it free (`var 2`); the naive one captures it
as `var 0` under the inner lambda. -/
def captureFixture : Bool :=
  (subst 0 (.var 0) (.lam (.lam (.var 2))) == .lam (.lam (.var 2))) &&
    (naiveSubst 0 (.var 0) (.lam (.lam (.var 2))) == .lam (.lam (.var 0)))

def substFreeFixture : Bool :=
  subst 0 (.lit 7) (.var 0) == .lit 7

def substBoundFixture : Bool :=
  subst 1 (.lit 7) (.lam (.var 1)) == .lam (.var 1)

/-! ## Evaluation-strategy lowering contract -/

inductive Strategy where
  | eager
  | lazy
  deriving Repr, BEq, DecidableEq

/-- Without a thunking transform only same-strategy lowering is accepted. -/
def loweringAllowed : Strategy -> Strategy -> Bool
  | .eager, .eager => true
  | .lazy, .lazy => true
  | _, _ => false

/-- With a modelled thunk/force transform, lazy source may target eager. -/
def loweringAllowedWithThunks : Strategy -> Strategy -> Bool -> Bool
  | .eager, .eager, _ => true
  | .lazy, .lazy, _ => true
  | .lazy, .eager, thunks => thunks
  | .eager, .lazy, _ => false

theorem lazy_to_eager_rejected : loweringAllowed .lazy .eager = false := rfl
theorem lazy_to_eager_without_thunks_rejected :
    loweringAllowedWithThunks .lazy .eager false = false := rfl
theorem lazy_to_eager_with_thunks_allowed :
    loweringAllowedWithThunks .lazy .eager true = true := rfl

/-! ## First-order logic subset -/

inductive PTerm where
  | var (index : Nat)
  | atom (name : String)
  | compound (functor : String) (args : List PTerm)
  deriving Repr, BEq

abbrev Subst := List (Prod Nat PTerm)

def lookupVar (s : Subst) (n : Nat) : Option PTerm :=
  (s.find? (fun entry => entry.1 == n)).map Prod.snd

/-- Resolve a variable chain with a small fuel bound. -/
def walk (fuel : Nat) (s : Subst) (t : PTerm) : PTerm :=
  match fuel, t with
  | 0, t => t
  | fuel + 1, .var n =>
    match lookupVar s n with
    | some t => walk fuel s t
    | none => .var n
  | _, .atom a => .atom a
  | fuel + 1, .compound f args => .compound f (args.map (walk fuel s))

def occurs (n : Nat) : PTerm -> Bool
  | .var m => n = m
  | .atom _ => false
  | .compound _ args => args.any (occurs n)

def compose (s2 s1 : Subst) : Subst :=
  s1.map (fun entry => (entry.1, walk 16 s2 entry.2)) ++ s2

/- Fuel-bounded unification.  `none` covers mismatch, occurs-check failure and
fuel exhaustion. -/
/- The two functions are mutually recursive. -/
mutual
def unify (fuel : Nat) (t u : PTerm) : Option Subst :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match t, u with
    | .var n, t => if occurs n t then none else some [(n, t)]
    | t, .var n => if occurs n t then none else some [(n, t)]
    | .atom a, .atom b => if a = b then some [] else none
    | .compound f xs, .compound g ys =>
      if f = g && xs.length = ys.length then unifyList fuel xs ys else none
    | _, _ => none

def unifyList (fuel : Nat) (xs ys : List PTerm) : Option Subst :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match xs, ys with
    | [], [] => some []
    | a :: as, b :: bs => do
      let s1 <- unify fuel a b
      let s2 <- unifyList fuel (as.map (walk 16 s1)) (bs.map (walk 16 s1))
      some (compose s2 s1)
    | _, _ => none
end

def unifyOccursCheck : Bool :=
  (unify 20 (.var 0) (.compound "f" [.var 0])).isNone

def unifyAtomSame : Bool := (unify 4 (.atom "p") (.atom "p")).isSome
def unifyAtomDistinct : Bool := (unify 4 (.atom "p") (.atom "q")).isNone

/-- A clause and a program; clause order is meaningful. -/
structure Clause where
  head : PTerm
  body : List PTerm
  deriving Repr

structure Program where
  clauses : List Clause
  deriving Repr

structure State where
  goals : List PTerm
  subst : Subst
  depth : Nat
  deriving Repr

structure SolveOutcome where
  solutions : List Subst
  exhausted : Bool
  deriving Repr

/-- Rename all variables in a clause so accidental capture is avoided. -/
def freshen (base : Nat) : PTerm -> PTerm
  | .var n => .var (n + base)
  | .atom a => .atom a
  | .compound f args => .compound f (args.map (freshen base))

def applySubst (s : Subst) (t : PTerm) : PTerm := walk 16 s t

def answerName (s : Subst) (n : Nat) : String :=
  match applySubst s (.var n) with
  | .atom a => a
  | .compound f _ => f
  | .var _ => "?"

/-- Expand the first goal against every clause, preserving clause order. -/
def expand (prog : Program) (st : State) : List State :=
  match st.goals with
  | [] => []
  | g :: gs =>
    let rec go (clauses : List Clause) (i : Nat) : List State :=
      match clauses with
      | [] => []
      | c :: rest =>
        let base := 1000 + st.depth * 32 + i * 4
        let c' : Clause :=
          { head := freshen base c.head, body := c.body.map (freshen base) }
        match unify 40 (applySubst st.subst g) c'.head with
        | none => go rest (i + 1)
        | some s1 =>
          { goals := c'.body ++ gs
            subst := compose s1 st.subst
            depth := st.depth + 1 } :: go rest (i + 1)
    go prog.clauses 0

def solveLoop (prog : Program) (n : Nat) (stack : List State) (sols : List Subst) : SolveOutcome :=
  match n with
  | 0 =>
    if stack.isEmpty then
      { solutions := sols.reverse, exhausted := false }
    else
      { solutions := sols.reverse, exhausted := true }
  | n + 1 =>
    match stack with
    | [] => { solutions := sols.reverse, exhausted := false }
    | st :: rest =>
      if st.goals.isEmpty then
        solveLoop prog n rest (st.subst :: sols)
      else
        solveLoop prog n (expand prog st ++ rest) sols

/-- Depth-first, left-to-right search.  `fuel` counts expansion steps.
`exhausted = true` means the search stopped because fuel ran out, which is
distinct from a complete search with no solutions. -/
def solve (prog : Program) (query : List PTerm) (fuel : Nat) : SolveOutcome :=
  solveLoop prog fuel [{ goals := query, subst := [], depth := 0 }] []

def solutionNames (out : SolveOutcome) (n : Nat) : List String :=
  out.solutions.map (fun s => answerName s n)

def pA : Program :=
  { clauses :=
      [ { head := .compound "p" [.atom "a"], body := [] }
      , { head := .compound "p" [.atom "b"], body := [] } ] }

def pB : Program :=
  { clauses :=
      [ { head := .compound "p" [.atom "b"], body := [] }
      , { head := .compound "p" [.atom "a"], body := [] } ] }

def queryP : List PTerm := [.compound "p" [.var 0]]

def loopProgram : Program :=
  { clauses := [ { head := .atom "loop", body := [.atom "loop"] } ] }

def solutionOrderA : Bool := solutionNames (solve pA queryP 20) 0 == ["a", "b"]
def solutionOrderB : Bool := solutionNames (solve pB queryP 20) 0 == ["b", "a"]

def solutionOrderDiffers : Bool :=
  solutionNames (solve pA queryP 20) 0 != solutionNames (solve pB queryP 20) 0

def loopExhausts : Bool := (solve loopProgram [.atom "loop"] 5).exhausted

def missingPredicateCompleteEmpty : Bool :=
  (solve pA [.atom "missing"] 20).solutions.isEmpty &&
    !(solve pA [.atom "missing"] 20).exhausted

def failedQueryHasNoSolutions : Bool :=
  solutionNames (solve pA [.atom "missing"] 20) 0 == []

/- Executable checks.  These are evaluated by the Lean interpreter; the
kernel-proved lowering contract is above.  The Ruby test independently mirrors
the same semantics, so this is a cross-implementation differential rather than
a kernel theorem for each fixture. -/
#eval strategyDistinguishes
#eval captureFixture
#eval substFreeFixture
#eval substBoundFixture
#eval unifyOccursCheck
#eval unifyAtomSame
#eval unifyAtomDistinct
#eval solutionOrderA
#eval solutionOrderB
#eval solutionOrderDiffers
#eval loopExhausts
#eval missingPredicateCompleteEmpty
#eval failedQueryHasNoSolutions
#eval solutionNames (solve pA queryP 20) 0
#eval solutionNames (solve pB queryP 20) 0

end ML50IR.Functional
