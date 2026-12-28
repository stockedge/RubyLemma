namespace ArgumentPreservation

inductive Unary where
  | neg | pos
  deriving DecidableEq

inductive Binary where
  | add | sub | mul | div | mod
  deriving DecidableEq

inductive Expr where
  | lit (n : Int)
  | localSlot (i : Nat)
  | unary (op : Unary) (a : Expr)
  | binary (op : Binary) (a b : Expr)

inductive Op where
  | push (n : Int)
  | load (i : Nat)
  | unary (op : Unary)
  | binary (op : Binary)
  deriving DecidableEq

abbrev Env := List (Option Int)
abbrev Stack := List Int

def applyOne : Unary → Int → Int
  | .neg, n => -n
  | .pos, n => n

def applyTwo : Binary → Int → Int → Option Int
  | .add, a, b => some (a+b)
  | .sub, a, b => some (a-b)
  | .mul, a, b => some (a*b)
  | .div, a, b => if b = 0 then none else some (Int.fdiv a b)
  | .mod, a, b => if b = 0 then none else some (Int.fmod a b)

def eval (env : Env) : Expr → Option Int
  | .lit n => some n
  | .localSlot i => env[i]?.join
  | .unary op a => (eval env a).map (applyOne op)
  | .binary op a b => do applyTwo op (← eval env a) (← eval env b)

def run (env : Env) : List Op → Stack → Option Stack
  | [], s => some s
  | .push n :: k, s => run env k (n::s)
  | .load i :: k, s => do run env k ((← env[i]?.join)::s)
  | .unary op :: k, x::s => run env k (applyOne op x::s)
  | .binary op :: k, y::x::s => do run env k ((← applyTwo op x y)::s)
  | _, _ => none

def emit : Expr → List Op → List Op
  | .lit n, k => .push n :: k
  | .localSlot i, k => .load i :: k
  | .unary op a, k => emit a (.unary op :: k)
  | .binary op a b, k => emit a (emit b (.binary op :: k))

theorem emit_correct (env : Env) (e : Expr) (k : List Op) (s : Stack) :
    run env (emit e k) s = (eval env e).bind (fun n => run env k (n::s)) := by
  induction e generalizing k s with
  | lit n => simp [emit, run, eval]
  | localSlot i => simp [emit, run, eval]
  | unary op a ih =>
    cases h : eval env a <;> simp [emit, ih, eval, h, run]
  | binary op a b ia ib =>
    cases ha : eval env a <;> cases hb : eval env b <;>
      simp [emit, ia, ib, eval, ha, hb, run]

def evalArgs (env : Env) : List Expr → Stack → Option Stack
  | [], s => some s
  | e::es, s => do evalArgs env es ((← eval env e)::s)

theorem args_correct (env : Env) (es : List Expr) (s : Stack) :
    run env (es.foldr emit []) s = evalArgs env es s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [emit_correct, evalArgs, ih]

end ArgumentPreservation