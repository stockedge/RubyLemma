import LeanRuby.CoreToRuby.Syntax

/-!
# One fuel-bounded evaluator for `Term`

`Semantics.eval` is the only definition of how `var`, `let`, constructors, projection, `cases` and
calls evaluate. A concrete language (`evalCore` in `Core.lean`, `evalRuby` in `RubySem.lean`)
supplies a `Semantics` record with exactly what differs between the two:

* its value type `V` and how a literal becomes a value;
* its primitive operations;
* how a value is built from a constructor application and how it is seen by `cases`/`proj`
  (`ValueView`).

Fuel plays the same role everywhere: it bounds the recursion depth, and `Semantics.eval` at `fuel = 0` is an error
(`Semantics.evalList` of an empty list needs no fuel and returns `.ok []`).
-/

namespace LeanRuby.CoreToRuby

/-- The constructor-level shape of a value, as `cases` and `proj` observe it. Numbers and strings
have no constructors to match on, so they are `scalar`.

Why `listCons` carries the tail as a value: `cases` binds `[head, tail]` to the arm's binders, and
the tail must be a value of the same language (`Val.list`, `RVal.array`). -/
inductive ValueView (V : Type) where
  | scalar
  | bool (b : Bool)
  | unit
  | listNil
  | listCons (head tail : V)
  | optNone
  | optSome (value : V)
  | adt (ctorName : String) (fields : List V)

def ValueView.map {V W : Type} (f : V → W) : ValueView V → ValueView W
  | .scalar => .scalar
  | .bool b => .bool b
  | .unit => .unit
  | .listNil => .listNil
  | .listCons h t => .listCons (f h) (f t)
  | .optNone => .optNone
  | .optSome x => .optSome (f x)
  | .adt cn fs => .adt cn (fs.map f)

/-- The fields a `cases` arm for `ctorName` binds, or `none` if the arm does not match. -/
def ValueView.ctorFields? {V : Type} (view : ValueView V) (ctorName : String) : Option (List V) :=
  match view with
  | .bool true => if ctorName == "Bool.true" then some [] else none
  | .bool false => if ctorName == "Bool.false" then some [] else none
  | .listNil => if ctorName == "List.nil" then some [] else none
  | .listCons h t => if ctorName == "List.cons" then some [h, t] else none
  | .optNone => if ctorName == "Option.none" then some [] else none
  | .optSome x => if ctorName == "Option.some" then some [x] else none
  -- `Unit` is an abbreviation of `PUnit`, and the frontend accepts either constructor name for
  -- the one unit value (see `Frontend/Lower.lean` and `Emit/Expr.lean`), so a `cases` arm may
  -- carry either.
  | .unit => if ctorName == "Unit.unit" || ctorName == "PUnit.unit" then some [] else none
  | .adt cn fs => if cn == ctorName then some fs else none
  | .scalar => none

/-- What a language must define for `Semantics.eval`.

`view` is a field instead of a language-specific `cases` matcher so that the constructor names an
arm may carry (`Bool.true`, `List.cons`, `Unit.unit`, ...) are interpreted in exactly one place,
`ValueView.ctorFields?`, for every language. -/
structure Semantics (Lit Prim V : Type) where
  litValue : Lit → V
  evalPrim : Prim → List V → Except String V
  view : V → ValueView V
  /-- Value of a constructor application `ctor typeName ctorName fields`. -/
  ofCtor : (typeName ctorName : String) → List V → V

def lookupEnv {V : Type} (env : List (String × V)) (x : String) : Except String V :=
  match env with
  | [] => .error s!"unbound variable: {x}"
  | (k, v) :: rest => if k == x then .ok v else lookupEnv rest x

def bindMany {V : Type} (xs : List String) (vs : List V) (env : List (String × V)) :
    Except String (List (String × V)) :=
  match xs, vs with
  | [], [] => .ok env
  | x :: xs', v :: vs' => do
    let env' ← bindMany xs' vs' env
    .ok ((x, v) :: env')
  | _, _ => .error "arity mismatch"

/-- When binder and field counts agree, `bindMany` prepends the corresponding pairs in order. -/
theorem bindMany_eq_zip_append {V : Type} (xs : List String) (vs : List V)
    (env : List (String × V)) (sameLength : xs.length = vs.length) :
    bindMany xs vs env = .ok (List.zip xs vs ++ env) := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp_all [bindMany]
  | cons name rest ih =>
    cases vs with
    | nil => simp at sameLength
    | cons value values =>
      simp only [List.length_cons, Nat.succ.injEq] at sameLength
      simp only [bindMany, ih values sameLength]
      rfl

#print axioms bindMany_eq_zip_append



/-- Re-labelling the values of an environment, for relating two languages' environments. -/
def mapEnv {V W : Type} (embed : V → W) (env : List (String × V)) : List (String × W) :=
  env.map fun (k, v) => (k, embed v)

mutual
  def Semantics.eval{Lit Prim V : Type} (sem : Semantics Lit Prim V) (prog : Program Lit Prim)
      (fuel : Nat) (env : List (String × V)) (e : Term Lit Prim) : Except String V :=
    match fuel with
    | 0 => .error "out of fuel"
    | fuel + 1 =>
      match e with
      | .lit l => .ok (sem.litValue l)
      | .var x => lookupEnv env x
      | .unreach => .error "unreachable branch"
      | .prim op args => do
        let vs ← Semantics.evalList sem prog fuel env args
        sem.evalPrim op vs
      | .ctor tn cn args => do
        let vs ← Semantics.evalList sem prog fuel env args
        .ok (sem.ofCtor tn cn vs)
      | .proj idx se => do
        let sv ← Semantics.eval sem prog fuel env se
        match sem.view sv with
        | .adt _ fs =>
          match fs[idx]? with
          | some v => .ok v
          | none => .error s!"projection index {idx} out of bounds"
        | _ => .error "projection on non-constructor"
      | .letE x rhs body => do
        let rv ← Semantics.eval sem prog fuel env rhs
        Semantics.eval sem prog fuel ((x, rv) :: env) body
      | .cases discr arms default? => do
        let dv ← Semantics.eval sem prog fuel env discr
        Semantics.evalCases sem prog fuel env dv arms default?
      | .call fn args => do
        let vs ← Semantics.evalList sem prog fuel env args
        match prog.findDecl? fn with
        | none => .error s!"unknown function: {fn}"
        | some d =>
          let callEnv ← bindMany (d.params.map (·.name)) vs []
          Semantics.eval sem prog fuel callEnv d.body

  def Semantics.evalList {Lit Prim V : Type} (sem : Semantics Lit Prim V)
      (prog : Program Lit Prim) (fuel : Nat) (env : List (String × V))
      (es : List (Term Lit Prim)) : Except String (List V) :=
    match es with
    | [] => .ok []
    | e :: rest => do
      let v ← Semantics.eval sem prog fuel env e
      let vs ← Semantics.evalList sem prog fuel env rest
      .ok (v :: vs)

  def Semantics.evalCases {Lit Prim V : Type} (sem : Semantics Lit Prim V)
      (prog : Program Lit Prim) (fuel : Nat) (env : List (String × V)) (dv : V)
      (arms : List (CaseArm (Term Lit Prim))) (default? : Option (Term Lit Prim)) :
      Except String V :=
    match arms with
    | [] =>
      match default? with
      | some d => Semantics.eval sem prog fuel env d
      | none => .error "non-exhaustive cases"
    | arm :: rest =>
      match (sem.view dv).ctorFields? arm.ctorName with
      | some fields => do
        let env' ← bindMany arm.binders fields env
        Semantics.eval sem prog fuel env' arm.body
      | none => Semantics.evalCases sem prog fuel env dv rest default?
end


/-- A selected constructor arm evaluates its body under the ordered field bindings. -/
theorem evalCases_selected_arm {Lit Prim V : Type} (sem : Semantics Lit Prim V)
    (prog : Program Lit Prim) (fuel : Nat) (env : List (String × V)) (value : V)
    (arm : CaseArm (Term Lit Prim)) (fields : List V) (result : V)
    (selected : (sem.view value).ctorFields? arm.ctorName = some fields)
    (sameLength : arm.binders.length = fields.length)
    (bodyEval : Semantics.eval sem prog fuel (List.zip arm.binders fields ++ env) arm.body = .ok result) :
    Semantics.evalCases sem prog fuel env value [arm] none = .ok result := by
  unfold Semantics.evalCases
  simp only [selected]
  rw [bindMany_eq_zip_append _ _ _ sameLength]
  exact bodyEval

#print axioms evalCases_selected_arm
end LeanRuby.CoreToRuby
