namespace ArgumentPreservation.Conditional

-- Comma-separated guards share a result. Only the first true guard wins.
def firstMatch (env : Env) (fallback : Term) : List (Guard × Term) → Option Int
  | [] => value env fallback
  | (g,body)::rest => do
    if ← evalGuard env g then value env body else firstMatch env fallback rest

def lowerCase (fallback : Term) : List (Guard × Term) → Term
  | [] => fallback
  | (g,body)::rest => lower g body (lowerCase fallback rest)

theorem lowerCase_correct (env : Env) (fallback : Term) (arms : List (Guard × Term)) :
    value env (lowerCase fallback arms) = firstMatch env fallback arms := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    obtain ⟨g,body⟩ := arm
    rw [lowerCase, value_lower, ih]
    rfl

theorem compileCase_correct (env : Env) (fallback : Term) (arms : List (Guard × Term))
    (k : Code) (s : Stack) :
    execute env (compileTerm (lowerCase fallback arms) k) s =
      (firstMatch env fallback arms).bind (fun n => execute env k (n::s)) := by
  rw [compile_correct, lowerCase_correct]

end ArgumentPreservation.Conditional
