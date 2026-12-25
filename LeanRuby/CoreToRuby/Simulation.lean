import LeanRuby.CoreToRuby.Semantics

/-!
# Theorems about `Semantics.eval`, once for every language

* Fuel monotonicity: `fuel` only bounds recursion depth, so a successful run is unchanged by more
  fuel.
* Simulation: if a translation re-labels literals and primitives (`Term.map`) and embeds values
  (`embed`) such that each language-specific piece commutes (`Simulation`), then every successful
  evaluation of the source term is matched, at the same fuel, by the translated term in the target
  language. The skeleton (variables, `let`, constructors, projection, `cases`, calls) is proved here
  once; a concrete compiler only has to discharge the four `Simulation` fields.
-/

namespace LeanRuby.CoreToRuby

variable {Lit Prim V : Type}

/-! ### Fuel monotonicity -/

mutual
  theorem Semantics.eval_fuel_succ
      (sem : Semantics Lit Prim V) (prog : Program Lit Prim) (fuel : Nat)
      (env : List (String × V)) (e : Term Lit Prim) (v : V)
      (h : sem.eval prog fuel env e = .ok v) :
      sem.eval prog (fuel + 1) env e = .ok v := by
    cases fuel with
    | zero => simp [Semantics.eval] at h
    | succ f =>
      cases e with
      | lit l => simpa [Semantics.eval] using h
      | var x => simpa [Semantics.eval] using h
      | unreach => simp [Semantics.eval] at h
      | prim op args =>
        simp only [Semantics.eval, bind, Except.bind] at h ⊢
        cases hArgs : Semantics.evalList sem prog f env args with
        | error err => simp [hArgs] at h
        | ok vs =>
          simp only [hArgs] at h
          rw [Semantics.evalList_fuel_succ sem prog f env args vs hArgs]
          exact h
      | ctor tn cn args =>
        simp only [Semantics.eval, bind, Except.bind] at h ⊢
        cases hArgs : Semantics.evalList sem prog f env args with
        | error err => simp [hArgs] at h
        | ok vs =>
          simp only [hArgs] at h
          rw [Semantics.evalList_fuel_succ sem prog f env args vs hArgs]
          exact h
      | proj idx se =>
        simp only [Semantics.eval, bind, Except.bind] at h ⊢
        cases hSe : Semantics.eval sem prog f env se with
        | error err => simp [hSe] at h
        | ok sv =>
          simp only [hSe] at h
          rw [Semantics.eval_fuel_succ sem prog f env se sv hSe]
          exact h
      | letE x rhs body =>
        simp only [Semantics.eval, bind, Except.bind] at h ⊢
        cases hRhs : Semantics.eval sem prog f env rhs with
        | error err => simp [hRhs] at h
        | ok rv =>
          simp only [hRhs] at h
          rw [Semantics.eval_fuel_succ sem prog f env rhs rv hRhs]
          exact Semantics.eval_fuel_succ sem prog f ((x, rv) :: env) body v h
      | cases discr arms default? =>
        simp only [Semantics.eval, bind, Except.bind] at h ⊢
        cases hDiscr : Semantics.eval sem prog f env discr with
        | error err => simp [hDiscr] at h
        | ok dv =>
          simp only [hDiscr] at h
          rw [Semantics.eval_fuel_succ sem prog f env discr dv hDiscr]
          exact Semantics.evalCases_fuel_succ sem prog f env dv arms default? v h
      | call fn args =>
        simp only [Semantics.eval, bind, Except.bind] at h ⊢
        cases hArgs : Semantics.evalList sem prog f env args with
        | error err => simp [hArgs] at h
        | ok vs =>
          simp only [hArgs] at h
          rw [Semantics.evalList_fuel_succ sem prog f env args vs hArgs]
          cases hDecl : prog.findDecl? fn with
          | none => simp [hDecl] at h
          | some d =>
            simp only [hDecl] at h ⊢
            cases hBind : bindMany (d.params.map (·.name)) vs [] with
            | error err => simp [hBind] at h
            | ok callEnv =>
              simp only [hBind] at h ⊢
              exact Semantics.eval_fuel_succ sem prog f callEnv d.body v h

  theorem Semantics.evalList_fuel_succ
      (sem : Semantics Lit Prim V) (prog : Program Lit Prim) (fuel : Nat)
      (env : List (String × V)) (es : List (Term Lit Prim)) (vs : List V)
      (h : Semantics.evalList sem prog fuel env es = .ok vs) :
      Semantics.evalList sem prog (fuel + 1) env es = .ok vs := by
    cases es with
    | nil => simpa [Semantics.evalList] using h
    | cons e rest =>
      simp only [Semantics.evalList, bind, Except.bind] at h ⊢
      cases hE : Semantics.eval sem prog fuel env e with
      | error err => simp [hE] at h
      | ok v =>
        simp only [hE] at h
        cases hRest : Semantics.evalList sem prog fuel env rest with
        | error err => simp [hRest] at h
        | ok vrest =>
          simp only [hRest] at h
          rw [Semantics.eval_fuel_succ sem prog fuel env e v hE,
            Semantics.evalList_fuel_succ sem prog fuel env rest vrest hRest]
          exact h

  theorem Semantics.evalCases_fuel_succ
      (sem : Semantics Lit Prim V) (prog : Program Lit Prim) (fuel : Nat)
      (env : List (String × V)) (dv : V)
      (arms : List (CaseArm (Term Lit Prim))) (default? : Option (Term Lit Prim)) (v : V)
      (h : Semantics.evalCases sem prog fuel env dv arms default? = .ok v) :
      Semantics.evalCases sem prog (fuel + 1) env dv arms default? = .ok v := by
    cases arms with
    | nil =>
      cases default? with
      | none => simp [Semantics.evalCases] at h
      | some d =>
        simp only [Semantics.evalCases] at h ⊢
        exact Semantics.eval_fuel_succ sem prog fuel env d v h
    | cons arm rest =>
      simp only [Semantics.evalCases] at h ⊢
      cases hMatch : (sem.view dv).ctorFields? arm.ctorName with
      | none =>
        simp only [hMatch] at h ⊢
        exact Semantics.evalCases_fuel_succ sem prog fuel env dv rest default? v h
      | some fields =>
        simp only [hMatch, bind, Except.bind] at h ⊢
        cases hBind : bindMany arm.binders fields env with
        | error err => simp [hBind] at h
        | ok env' =>
          simp only [hBind] at h ⊢
          exact Semantics.eval_fuel_succ sem prog fuel env' arm.body v h
end

theorem Semantics.eval_fuel_mono
    (sem : Semantics Lit Prim V) (prog : Program Lit Prim) (env : List (String × V))
    (e : Term Lit Prim) (v : V) {fuel fuel' : Nat}
    (hFuel : fuel ≤ fuel')
    (h : sem.eval prog fuel env e = .ok v) :
    sem.eval prog fuel' env e = .ok v := by
  induction hFuel with
  | refl => exact h
  | step _ ih => exact Semantics.eval_fuel_succ sem prog _ env e v ih

/-! ### Simulation -/

section Simulation

variable {Lit₁ Lit₂ Prim₁ Prim₂ V₁ V₂ : Type}

/-- The four facts a translation `(mapLit, mapPrim, embed)` from `source` to `target` has to
establish. Primitive soundness is one-directional on purpose: it is only about successful
evaluations, which is all `Simulation.eval_ok` transports. -/
structure Simulation (source : Semantics Lit₁ Prim₁ V₁) (target : Semantics Lit₂ Prim₂ V₂)
    (mapLit : Lit₁ → Lit₂) (mapPrim : Prim₁ → Prim₂) (embed : V₁ → V₂) : Prop where
  lit : ∀ l, target.litValue (mapLit l) = embed (source.litValue l)
  prim : ∀ op args v, source.evalPrim op args = .ok v →
    target.evalPrim (mapPrim op) (args.map embed) = .ok (embed v)
  view : ∀ v, target.view (embed v) = (source.view v).map embed
  ofCtor : ∀ typeName ctorName fields,
    target.ofCtor typeName ctorName (fields.map embed) =
      embed (source.ofCtor typeName ctorName fields)

theorem ValueView.ctorFields?_map (embed : V₁ → V₂) (view : ValueView V₁) (ctorName : String) :
    (view.map embed).ctorFields? ctorName = (view.ctorFields? ctorName).map (List.map embed) := by
  cases view with
  | scalar => rfl
  | bool b => cases b <;> simp only [ValueView.map, ValueView.ctorFields?] <;> split <;> simp
  | unit => simp only [ValueView.map, ValueView.ctorFields?]; split <;> simp
  | listNil => simp only [ValueView.map, ValueView.ctorFields?]; split <;> simp
  | listCons h t => simp only [ValueView.map, ValueView.ctorFields?]; split <;> simp
  | optNone => simp only [ValueView.map, ValueView.ctorFields?]; split <;> simp
  | optSome x => simp only [ValueView.map, ValueView.ctorFields?]; split <;> simp
  | adt cn fs => simp only [ValueView.map, ValueView.ctorFields?]; split <;> simp

theorem lookupEnv_map (embed : V₁ → V₂) (env : List (String × V₁)) (x : String) (v : V₁)
    (h : lookupEnv env x = .ok v) :
    lookupEnv (mapEnv embed env) x = .ok (embed v) := by
  induction env with
  | nil => simp [lookupEnv] at h
  | cons hd rest ih =>
    rcases hd with ⟨k, val⟩
    simp only [lookupEnv] at h
    simp only [mapEnv, List.map_cons, lookupEnv]
    by_cases hEq : (k == x) = true
    · simp only [hEq, ite_true] at h ⊢
      cases h
      rfl
    · have hEqF : (k == x) = false := Bool.eq_false_iff.mpr hEq
      simp only [hEqF, Bool.false_eq_true, ite_false] at h ⊢
      exact ih h

theorem bindMany_map (embed : V₁ → V₂) (xs : List String) (vs : List V₁)
    (env env' : List (String × V₁)) (h : bindMany xs vs env = .ok env') :
    bindMany xs (vs.map embed) (mapEnv embed env) = .ok (mapEnv embed env') := by
  induction xs generalizing vs env' with
  | nil =>
    cases vs with
    | nil =>
      simp only [bindMany, Except.ok.injEq] at h
      subst h
      rfl
    | cons _ _ => simp [bindMany] at h
  | cons x xs' ih =>
    cases vs with
    | nil => simp [bindMany] at h
    | cons v vs' =>
      simp only [bindMany, bind, Except.bind] at h
      cases hRest : bindMany xs' vs' env with
      | error e => simp [hRest] at h
      | ok envMid =>
        simp only [hRest, Except.ok.injEq] at h
        subst h
        simp only [List.map_cons, bindMany, bind, Except.bind]
        rw [ih vs' envMid hRest]
        rfl

theorem find_decl_map (mapLit : Lit₁ → Lit₂) (mapPrim : Prim₁ → Prim₂)
    (decls : List (Definition Lit₁ Prim₁)) (fn : String) (d : Definition Lit₁ Prim₁)
    (h : decls.find? (·.name == fn) = some d) :
    (decls.map (Definition.map mapLit mapPrim)).find? (·.name == fn) =
      some (d.map mapLit mapPrim) := by
  induction decls with
  | nil => simp at h
  | cons hd rest ih =>
    simp only [List.find?] at h
    simp only [List.map_cons, List.find?]
    have hName : (hd.map mapLit mapPrim).name = hd.name := rfl
    rw [hName]
    by_cases hEq : (hd.name == fn) = true
    · simp only [hEq] at h ⊢
      cases h
      rfl
    · have hEqF : (hd.name == fn) = false := Bool.eq_false_iff.mpr hEq
      simp only [hEqF] at h ⊢
      exact ih h

theorem Program.findDecl?_map (mapLit : Lit₁ → Lit₂) (mapPrim : Prim₁ → Prim₂)
    (prog : Program Lit₁ Prim₁) (fn : String) (d : Definition Lit₁ Prim₁)
    (h : prog.findDecl? fn = some d) :
    (prog.map mapLit mapPrim).findDecl? fn = some (d.map mapLit mapPrim) :=
  find_decl_map mapLit mapPrim prog.decls fn d h

variable {source : Semantics Lit₁ Prim₁ V₁} {target : Semantics Lit₂ Prim₂ V₂}
  {mapLit : Lit₁ → Lit₂} {mapPrim : Prim₁ → Prim₂} {embed : V₁ → V₂}

mutual
  theorem Simulation.eval_ok (sim : Simulation source target mapLit mapPrim embed)
      (prog : Program Lit₁ Prim₁) (fuel : Nat) (env : List (String × V₁)) (e : Term Lit₁ Prim₁)
      (v : V₁) (hEval : source.eval prog fuel env e = .ok v) :
      target.eval (prog.map mapLit mapPrim) fuel (mapEnv embed env) (e.map mapLit mapPrim) =
        .ok (embed v) := by
    cases fuel with
    | zero => simp [Semantics.eval] at hEval
    | succ fuel' =>
      cases e with
      | lit l =>
        simp only [Semantics.eval, Except.ok.injEq] at hEval
        subst hEval
        simp only [Term.map, Semantics.eval]
        rw [sim.lit]
      | var x =>
        simp only [Semantics.eval] at hEval
        simp only [Term.map, Semantics.eval]
        exact lookupEnv_map embed env x v hEval
      | unreach =>
        simp [Semantics.eval] at hEval
      | prim op args =>
        simp only [Semantics.eval, bind, Except.bind] at hEval
        cases hArgs : Semantics.evalList source prog fuel' env args with
        | error err => simp [hArgs] at hEval
        | ok vs =>
          simp only [hArgs] at hEval
          have hRArgs := sim.evalList_ok prog fuel' env args vs hArgs
          simp only [Term.map, Semantics.eval, bind, Except.bind]
          rw [hRArgs]
          exact sim.prim op vs v hEval
      | ctor tn cn args =>
        simp only [Semantics.eval, bind, Except.bind] at hEval
        cases hArgs : Semantics.evalList source prog fuel' env args with
        | error err => simp [hArgs] at hEval
        | ok vs =>
          simp only [hArgs, Except.ok.injEq] at hEval
          subst hEval
          have hRArgs := sim.evalList_ok prog fuel' env args vs hArgs
          simp only [Term.map, Semantics.eval, bind, Except.bind]
          simp only [hRArgs, sim.ofCtor]
      | proj idx se =>
        simp only [Semantics.eval, bind, Except.bind] at hEval
        cases hSe : source.eval prog fuel' env se with
        | error err => simp [hSe] at hEval
        | ok sv =>
          simp only [hSe] at hEval
          have hRSe := sim.eval_ok prog fuel' env se sv hSe
          simp only [Term.map, Semantics.eval, bind, Except.bind]
          simp only [hRSe, sim.view]
          cases hView : source.view sv with
          | adt cn fs =>
            simp only [hView] at hEval
            cases hIdx : fs[idx]? with
            | none => simp [hIdx] at hEval
            | some fv =>
              simp only [hIdx, Except.ok.injEq] at hEval
              subst hEval
              simp [ValueView.map, hIdx]
          | _ => simp [hView] at hEval
      | letE x rhs body =>
        simp only [Semantics.eval, bind, Except.bind] at hEval
        cases hRhs : source.eval prog fuel' env rhs with
        | error err => simp [hRhs] at hEval
        | ok rv =>
          simp only [hRhs] at hEval
          have hRRhs := sim.eval_ok prog fuel' env rhs rv hRhs
          have hRBody := sim.eval_ok prog fuel' ((x, rv) :: env) body v hEval
          simp only [Term.map, Semantics.eval, bind, Except.bind]
          rw [hRRhs]
          exact hRBody
      | cases discr arms default? =>
        simp only [Semantics.eval, bind, Except.bind] at hEval
        cases hDiscr : source.eval prog fuel' env discr with
        | error err => simp [hDiscr] at hEval
        | ok dv =>
          simp only [hDiscr] at hEval
          have hRDiscr := sim.eval_ok prog fuel' env discr dv hDiscr
          have hRCases := sim.evalCases_ok prog fuel' env dv arms default? v hEval
          simp only [Term.map, Semantics.eval, bind, Except.bind]
          rw [hRDiscr]
          exact hRCases
      | call fn args =>
        simp only [Semantics.eval, bind, Except.bind] at hEval
        cases hArgs : Semantics.evalList source prog fuel' env args with
        | error err => simp [hArgs] at hEval
        | ok vs =>
          simp only [hArgs] at hEval
          cases hDecl : prog.findDecl? fn with
          | none => simp [hDecl] at hEval
          | some d =>
            simp only [hDecl] at hEval
            cases hBind : bindMany (d.params.map (·.name)) vs [] with
            | error err => simp [hBind] at hEval
            | ok callEnv =>
              simp only [hBind] at hEval
              have hRArgs := sim.evalList_ok prog fuel' env args vs hArgs
              have hRDecl := Program.findDecl?_map mapLit mapPrim prog fn d hDecl
              have hRBind : bindMany (d.params.map (·.name)) (vs.map embed) [] =
                  .ok (mapEnv embed callEnv) :=
                bindMany_map embed (d.params.map (·.name)) vs [] callEnv hBind
              have hRBody := sim.eval_ok prog fuel' callEnv d.body v hEval
              simp only [Term.map, Semantics.eval, bind, Except.bind]
              rw [hRArgs, hRDecl]
              simp only [Definition.map]
              rw [hRBind]
              exact hRBody

  theorem Simulation.evalList_ok (sim : Simulation source target mapLit mapPrim embed)
      (prog : Program Lit₁ Prim₁) (fuel : Nat) (env : List (String × V₁))
      (es : List (Term Lit₁ Prim₁)) (vs : List V₁)
      (hEval : Semantics.evalList source prog fuel env es = .ok vs) :
      Semantics.evalList target (prog.map mapLit mapPrim) fuel (mapEnv embed env)
        (Term.mapList mapLit mapPrim es) = .ok (vs.map embed) := by
    cases es with
    | nil =>
      simp only [Semantics.evalList, Except.ok.injEq] at hEval
      subst hEval
      simp [Term.mapList, Semantics.evalList]
    | cons e rest =>
      simp only [Semantics.evalList, bind, Except.bind] at hEval
      cases hE : source.eval prog fuel env e with
      | error err => simp [hE] at hEval
      | ok v =>
        simp only [hE] at hEval
        cases hRest : Semantics.evalList source prog fuel env rest with
        | error err => simp [hRest] at hEval
        | ok vrest =>
          simp only [hRest, Except.ok.injEq] at hEval
          subst hEval
          have hRE := sim.eval_ok prog fuel env e v hE
          have hRRest := sim.evalList_ok prog fuel env rest vrest hRest
          simp only [Term.mapList, List.map_cons, Semantics.evalList, bind, Except.bind]
          rw [hRE, hRRest]

  theorem Simulation.evalCases_ok (sim : Simulation source target mapLit mapPrim embed)
      (prog : Program Lit₁ Prim₁) (fuel : Nat) (env : List (String × V₁)) (dv : V₁)
      (arms : List (CaseArm (Term Lit₁ Prim₁))) (default? : Option (Term Lit₁ Prim₁)) (v : V₁)
      (hEval : Semantics.evalCases source prog fuel env dv arms default? = .ok v) :
      Semantics.evalCases target (prog.map mapLit mapPrim) fuel (mapEnv embed env) (embed dv)
        (Term.mapArms mapLit mapPrim arms) (Term.mapOpt mapLit mapPrim default?) =
        .ok (embed v) := by
    cases arms with
    | nil =>
      cases default? with
      | none => simp [Semantics.evalCases] at hEval
      | some d =>
        simp only [Semantics.evalCases] at hEval
        simp only [Term.mapArms, Term.mapOpt, Semantics.evalCases]
        exact sim.eval_ok prog fuel env d v hEval
    | cons arm rest =>
      simp only [Semantics.evalCases] at hEval
      simp only [Term.mapArms, Semantics.evalCases, sim.view, ValueView.ctorFields?_map]
      cases hMatch : (source.view dv).ctorFields? arm.ctorName with
      | none =>
        simp only [hMatch, Option.map_none] at hEval ⊢
        exact sim.evalCases_ok prog fuel env dv rest default? v hEval
      | some fields =>
        simp only [hMatch, Option.map_some, bind, Except.bind] at hEval ⊢
        cases hBind : bindMany arm.binders fields env with
        | error err => simp [hBind] at hEval
        | ok env' =>
          simp only [hBind] at hEval
          have hRBind := bindMany_map embed arm.binders fields env env' hBind
          rw [hRBind]
          exact sim.eval_ok prog fuel env' arm.body v hEval
end

end Simulation

end LeanRuby.CoreToRuby
