import ML50.Core

namespace ML50.Functional

inductive Term where
  | lit (n : Nat)
  | var (index : Nat)
  | lam (body : Term)
  | app (fn arg : Term)
  | add (a b : Term)
  | loop
  | fail
  | tick (body : Term)
  deriving Repr

inductive Value where
  | num (n : Nat)
  | closure (body : Term) (env : List Value)
  | delayed (body : Term) (env : List Value)

inductive Fault where
  | exhausted | unbound | wrongType | forced
  deriving Repr, DecidableEq

inductive Strategy where
  | eager | byName
  deriving DecidableEq

abbrev Result := Except Fault Value

def eval (s : Strategy) : Nat → List Value → Term → Result
  | 0, _, _ => .error .exhausted
  | n+1, env, term =>
    match term with
    | .lit x => .ok (.num x)
    | .loop => eval s n env .loop
    | .fail => .error .forced
    | .tick e => eval s n env e
    | .lam b => .ok (.closure b env)
    | .var i =>
      match env[i]? with
      | none => .error .unbound
      | some (.delayed b saved) => eval s n saved b
      | some v => .ok v
    | .add a b => do
      let .num x ← eval s n env a | throw .wrongType
      let .num y ← eval s n env b | throw .wrongType
      return .num (x + y)
    | .app fn arg => do
      let .closure body saved ← eval s n env fn | throw .wrongType
      let x ← if s = .eager then eval s n env arg else pure (.delayed arg env)
      eval s n (x :: saved) body

def observe (v : Result) : Except Fault Nat := do
  let .num n ← v | throw .wrongType
  return n

open Term

def constFn := lam (lam (var 1))
def ignoreArg (arg : Term) := app (app constFn (lit 7)) arg
def applyFn := lam (lam (app (var 1) (var 0)))
def capture (x y : Nat) :=
  app (lam (app (lam (app (lam (app (var 1) (lit 0))) (lit y))) (lam (var 1)))) (lit x)

theorem loop_exhausts (s : Strategy) (n : Nat) (env : List Value) :
    eval s n env .loop = .error .exhausted := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem eager_demands (n : Nat) : eval .eager (n+4) [] (ignoreArg .loop) = .error .exhausted := by
  simp [ignoreArg, constFn, eval, loop_exhausts, bind, Except.bind]

theorem lazy_ignores (arg : Term) : eval .byName 8 [] (ignoreArg arg) = .ok (.num 7) := by
  rfl

theorem lexical_eager (x y : Nat) : eval .eager 16 [] (capture x y) = .ok (.num x) := by rfl
theorem lexical_lazy (x y : Nat) : eval .byName 16 [] (capture x y) = .ok (.num x) := by rfl

abbrev Fact := Nat × Nat

-- Unify edge(X,Y), edge(Y,Z) against ordered ground facts. Each choice
-- extends the current binding only within the corresponding branch.
def paths (facts : List Fact) (x : Nat) : List Nat :=
  facts.flatMap fun (a,b) =>
    if x = a then facts.filterMap fun (c,d) => if b = c then some d else none
    else []

def insertAnswer (n : Nat) : List Nat → List Nat
  | [] => [n]
  | x :: xs => if n < x then n :: x :: xs else if n = x then x :: xs else x :: insertAnswer n xs

def answers (trace : List Nat) := trace.foldr insertAnswer []

theorem insert_membership (x n : Nat) (xs : List Nat) :
    x ∈ insertAnswer n xs ↔ x = n ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertAnswer]
  | cons y ys ih =>
    simp only [insertAnswer]
    split
    · simp
    split
    · subst y; simp
    · simp only [List.mem_cons, ih]; exact or_left_comm

theorem answers_membership (x : Nat) (xs : List Nat) : x ∈ answers xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [answers]
  | cons y ys ih =>
    change x ∈ insertAnswer y (answers ys) ↔ _
    rw [insert_membership, ih, List.mem_cons]

theorem order_observable : paths [(0,1),(1,2),(1,1)] 0 ≠ paths [(0,1),(1,1),(1,2)] 0 := by decide
theorem same_answers :
    answers (paths [(0,1),(1,2),(1,1)] 0) = answers (paths [(0,1),(1,1),(1,2)] 0) := by decide
theorem repeated_solution : paths [(0,1),(1,2),(1,2)] 0 = [2,2] := by decide

inductive Target where
  | strict | name | need
  deriving DecidableEq

-- Closed natural-number fragment. Every binder receives a fresh lexical name.
-- The target harness supplies memo, tick and explicit fault markers.
def emit (mode : Target) (depth : Nat) : Term → Option String
  | .lit x => if x ≤ 9007199254740991 then some (toString x) else none
  | .var i =>
    if i ≥ depth then none else
    some ("v" ++ toString (depth - i - 1) ++ (if mode = .strict then "" else "()"))
  | .lam b => do
    let body ← emit mode (depth+1) b
    return "(v" ++ toString depth ++ "=>" ++ body ++ ")"
  | .app f a => do
    let fn ← emit mode depth f
    let arg ← emit mode depth a
    let wrapped := match mode with
      | .strict => arg
      | .name => "(()=>" ++ arg ++ ")"
      | .need => "memo(()=>" ++ arg ++ ")"
    return "apply(" ++ fn ++ "," ++ wrapped ++ ")"
  | .loop => some "fault('loop')"
  | .fail => some "fault('forced')"
  | .tick e => do return "tick(()=>" ++ (← emit mode depth e) ++ ")"
  | .add x y => do return "add(" ++ (← emit mode depth x) ++ "," ++ (← emit mode depth y) ++ ")"

theorem reject_open (m : Target) (d i : Nat) (h : d ≤ i) : emit m d (.var i) = none := by
  simp [emit, h]

end ML50.Functional
