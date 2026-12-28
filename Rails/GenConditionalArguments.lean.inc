namespace ArgumentPreservation.Conditional

inductive Comparison where
  | lt | le | eq | ge | gt
  deriving DecidableEq

def test : Comparison → Int → Int → Bool
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
  | .eq, x, y => decide (x = y)
  | .ge, x, y => decide (x ≥ y)
  | .gt, x, y => decide (x > y)

inductive Term where
  | lit (n : Int)
  | localSlot (i : Nat)
  | unary (op : Unary) (a : Term)
  | binary (op : Binary) (a b : Term)
  | choose (cmp : Comparison) (a b yes no : Term)

inductive Code where
  | done
  | step (op : Op) (rest : Code)
  | branch (cmp : Comparison) (yes no : Code)
  deriving DecidableEq

def value (env : Env) : Term → Option Int
  | .lit n => some n
  | .localSlot i => env[i]?.join
  | .unary op a => (value env a).map (applyOne op)
  | .binary op a b => do applyTwo op (← value env a) (← value env b)
  | .choose cmp a b yes no => do
    if test cmp (← value env a) (← value env b) then value env yes else value env no

def execute (env : Env) : Code → Stack → Option Stack
  | .done, s => some s
  | .step op rest, s => do execute env rest (← run env [op] s)
  | .branch cmp yes no, y::x::s =>
    if test cmp x y then execute env yes s else execute env no s
  | .branch _ _ _, _ => none

def compileTerm : Term → Code → Code
  | .lit n, k => .step (.push n) k
  | .localSlot i, k => .step (.load i) k
  | .unary op a, k => compileTerm a (.step (.unary op) k)
  | .binary op a b, k => compileTerm a (compileTerm b (.step (.binary op) k))
  | .choose cmp a b yes no, k =>
    compileTerm a (compileTerm b (.branch cmp (compileTerm yes k) (compileTerm no k)))

theorem compile_correct (env : Env) (e : Term) (k : Code) (s : Stack) :
    execute env (compileTerm e k) s = (value env e).bind (fun n => execute env k (n::s)) := by
  induction e generalizing k s with
  | lit n => simp [compileTerm, execute, run, value]
  | localSlot i => cases h : env[i]?.join <;> simp [compileTerm, execute, run, value, h]
  | unary op a ih =>
    cases h : value env a <;> simp [compileTerm, ih, value, h, execute, run]
  | binary op a b ia ib =>
    cases ha : value env a <;> cases hb : value env b <;>
      simp [compileTerm, ia, ib, value, ha, hb, execute, run]
    rename_i x y
    cases applyTwo op x y <;> rfl
  | choose cmp a b yes no ia ib iy ino =>
    cases ha : value env a <;> cases hb : value env b <;>
      simp [compileTerm, ia, ib, value, ha, hb, execute]
    split <;> simp_all

def evalList (env : Env) : List Term → Stack → Option Stack
  | [], s => some s
  | e::es, s => do evalList env es ((← value env e)::s)

theorem list_correct (env : Env) (es : List Term) (s : Stack) :
    execute env (es.foldr compileTerm .done) s = evalList env es s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [compile_correct, evalList, ih]

inductive Insn where
  | step (op : Op)
  | cmp (op : Comparison)
  | brFalse (target : Nat)
  | brTrue (target : Nat)
  | jump (target : Nat)

def decode (ops : List Insn) : Nat → Nat → Option Code
  | 0, _ => none
  | fuel+1, pc =>
    if pc = ops.length then some .done else do
      match ← ops[pc]? with
      | .step op => return .step op (← decode ops fuel (pc+1))
      | .jump target => decode ops fuel target
      | .cmp op =>
        match ← ops[pc+1]? with
        | .brFalse target => return .branch op (← decode ops fuel (pc+2)) (← decode ops fuel target)
        | .brTrue target => return .branch op (← decode ops fuel target) (← decode ops fuel (pc+2))
        | _ => none
      | _ => none

end ArgumentPreservation.Conditional