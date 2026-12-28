namespace ArgumentPreservation.Conditional

inductive Guard where
  | cmp (op : Comparison) (a b : Term)
  | both (a b : Guard)
  | either (a b : Guard)

def evalGuard (env : Env) : Guard → Option Bool
  | .cmp op a b => do return test op (← value env a) (← value env b)
  | .both a b => do if ← evalGuard env a then evalGuard env b else some false
  | .either a b => do if ← evalGuard env a then some true else evalGuard env b

def lower : Guard → Term → Term → Term
  | .cmp op a b, yes, no => .choose op a b yes no
  | .both a b, yes, no => lower a (lower b yes no) no
  | .either a b, yes, no => lower a yes (lower b yes no)

theorem value_lower (env : Env) (g : Guard) (yes no : Term) :
    value env (lower g yes no) =
      (evalGuard env g).bind (fun flag => if flag then value env yes else value env no) := by
  induction g generalizing yes no with
  | cmp op a b =>
    cases ha : value env a <;> cases hb : value env b <;> simp [lower, value, evalGuard, ha, hb]
  | both a b ia ib =>
    cases h : evalGuard env a with
    | none => simp [lower, ia, evalGuard, h]
    | some v => cases v <;> simp [lower, ia, ib, evalGuard, h]
  | either a b ia ib =>
    cases h : evalGuard env a with
    | none => simp [lower, ia, evalGuard, h]
    | some v => cases v <;> simp [lower, ia, ib, evalGuard, h]

theorem shortCircuit_correct (env : Env) (g : Guard) (yes no : Term) (k : Code) (s : Stack) :
    execute env (compileTerm (lower g yes no) k) s =
      ((evalGuard env g).bind (fun flag => if flag then value env yes else value env no)).bind
        (fun n => execute env k (n::s)) := by
  rw [compile_correct, value_lower]

end ArgumentPreservation.Conditional