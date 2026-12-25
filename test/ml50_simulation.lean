import ML50

open ML50

-- Each invocation must fail with precisely one missing premise. The final
-- invocation checks the same term with all premises available.
example {prof : SemanticProfile} {ctx : TyCtx} {env : Env} {e : Expr} {ty : Ty} {fuel : Nat}
    (hw : prof.intWidth = .unbounded) (ht : HasType ctx e ty)
    (henv : EnvWellTyped ctx env) (hfuel : exprDepth e ≤ fuel) :
    ∃ v, eval prof fuel env e = .ok v ∧ ValHasType v ty := by
  fail_if_success
    clear hfuel
    exact eval_well_typed_sound hw ht henv (by assumption)
  fail_if_success
    clear henv
    exact eval_well_typed_sound hw ht (by assumption) hfuel
  fail_if_success
    clear hw
    exact eval_well_typed_sound (by assumption) ht henv hfuel
  fail_if_success
    clear ht
    exact eval_well_typed_sound hw (by assumption) henv hfuel
  exact eval_well_typed_sound hw ht henv hfuel

-- A trivial postcondition hides the difference between floor and truncation.
example :
    let e := Expr.bin .div (.lit (.int (-3))) (.lit (.int 2))
    UnidirectionalPreserves pythonProfile cProfile 4 e e (fun _ _ => True) ∧
    ¬ RefinesOn [[]] (fun _ => True)
      (runBehavior pythonProfile 4 e) (runBehavior cProfile 4 e) := by
  intro e
  constructor
  · exact fun _ _ _ _ => ⟨.int (-1), rfl, trivial⟩
  · intro h
    have eq := (h.2 [] (by simp)).2.1 (.returned (.int (-1))) rfl
    change Observation.returned (.int (-2)) = .returned (.int (-1)) at eq
    simp at eq
