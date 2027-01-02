import ML50.Core

namespace ML50

abbrev TyCtx := List (String × Ty)

def lookupTy (ctx : TyCtx) (name : String) : Option Ty :=
  match ctx with
  | [] => Option.none
  | (k, t) :: rest => if k = name then Option.some t else lookupTy rest name

inductive ValHasType : Val → Ty → Prop
  | int (n : Int) : ValHasType (.int n) .int
  | bool (b : Bool) : ValHasType (.bool b) .bool
  | str (s : String) : ValHasType (.str s) .str
  | none (t : Ty) : ValHasType .none (.option t)
  | some {v : Val} {t : Ty} : ValHasType v t → ValHasType v (.option t)
  | listNil (t : Ty) : ValHasType (.list []) (.list t)
  | listCons {v : Val} {xs : List Val} {t : Ty} :
      ValHasType v t → ValHasType (.list xs) (.list t) →
      ValHasType (.list (v :: xs)) (.list t)

def EnvWellTyped (ctx : TyCtx) (env : Env) : Prop :=
  ∀ name ty, lookupTy ctx name = Option.some ty →
    ∃ v, lookupEnv env name = Option.some v ∧ ValHasType v ty

theorem envWellTyped_cons {ctx : TyCtx} {env : Env} {name : String} {v : Val} {ty : Ty}
    (henv : EnvWellTyped ctx env) (hv : ValHasType v ty) :
    EnvWellTyped ((name, ty) :: ctx) ((name, v) :: env) := by
  intro k t hk
  simp only [lookupTy, lookupEnv] at hk ⊢
  by_cases h : name = k
  · simp [h] at hk
    subst hk
    exact ⟨v, by simp [h], hv⟩
  · simp [h] at hk ⊢
    exact henv k t hk

/-- The sound fragment excludes division and modulo. See eval_well_typed_sound
for the width, environment and fuel assumptions. -/
inductive HasType : TyCtx → Expr → Ty → Prop
  | litInt {ctx} (n : Int) : HasType ctx (.lit (.int n)) .int
  | litBool {ctx} (b : Bool) : HasType ctx (.lit (.bool b)) .bool
  | litStr {ctx} (s : String) : HasType ctx (.lit (.str s)) .str
  | var {ctx} {name : String} {ty : Ty} :
      lookupTy ctx name = Option.some ty → HasType ctx (.var name) ty
  | neg {ctx} {e : Expr} : HasType ctx e .int → HasType ctx (.neg e) .int
  | not {ctx} {e : Expr} : HasType ctx e .bool → HasType ctx (.not e) .bool
  | arith {ctx} {op : BinOp} {l r : Expr} :
      (op = .add ∨ op = .sub ∨ op = .mul) →
      HasType ctx l .int → HasType ctx r .int → HasType ctx (.bin op l r) .int
  | cmp {ctx} {op : BinOp} {l r : Expr} :
      (op = .lt ∨ op = .le) →
      HasType ctx l .int → HasType ctx r .int → HasType ctx (.bin op l r) .bool
  | eq {ctx} {l r : Expr} {t : Ty} :
      HasType ctx l t → HasType ctx r t → HasType ctx (.bin .eq l r) .bool
  | logic {ctx} {op : BinOp} {l r : Expr} :
      (op = .and ∨ op = .or) →
      HasType ctx l .bool → HasType ctx r .bool → HasType ctx (.bin op l r) .bool
  | ite {ctx} {c t e : Expr} {ty : Ty} :
      HasType ctx c .bool → HasType ctx t ty → HasType ctx e ty →
      HasType ctx (.ite c t e) ty
  | letIn {ctx} {name : String} {v b : Expr} {tv tb : Ty} :
      HasType ctx v tv → HasType ((name, tv) :: ctx) b tb →
      HasType ctx (.letIn name v b) tb

def PureArithExpr : Expr → Bool
  | .lit (.int _) => true
  | .lit (.bool _) => true
  | .lit (.str _) => true
  | .var _ => true
  | .neg e => PureArithExpr e
  | .not e => PureArithExpr e
  | .bin .div _ _ => false
  | .bin .mod _ _ => false
  | .bin _ l r => PureArithExpr l && PureArithExpr r
  | .ite c t e => PureArithExpr c && PureArithExpr t && PureArithExpr e
  | .letIn _ v b => PureArithExpr v && PureArithExpr b
  | .lit _ => false

def exprDepth : Expr → Nat
  | .lit _ => 1
  | .var _ => 1
  | .neg e => exprDepth e + 1
  | .not e => exprDepth e + 1
  | .bin _ l r => max (exprDepth l) (exprDepth r) + 1
  | .ite c t e => max (exprDepth c) (max (exprDepth t) (exprDepth e)) + 1
  | .letIn _ v b => max (exprDepth v) (exprDepth b) + 1

private theorem isTruthy_bool (mode : TruthinessMode) (b : Bool) :
    isTruthy mode (.bool b) = Option.some b := by
  cases mode <;> rfl

private theorem normalizeInt_unbounded (prof : SemanticProfile)
    (hw : prof.intWidth = .unbounded) (n : Int) :
    normalizeInt prof n = .ok (.int n) := by
  simp [normalizeInt, hw, intBounds]

/-- Type soundness for the pure fragment over any unbounded profile (Ruby/Python):
    well-typed expressions with sufficient fuel always terminate with a well-typed value. -/
theorem eval_well_typed_sound
    {prof : SemanticProfile} (hw : prof.intWidth = .unbounded)
    {ctx : TyCtx} {env : Env} {e : Expr} {ty : Ty} {fuel : Nat}
    (ht : HasType ctx e ty)
    (henv : EnvWellTyped ctx env)
    (hfuel : exprDepth e ≤ fuel) :
    ∃ v, eval prof fuel env e = .ok v ∧ ValHasType v ty := by
  induction ht generalizing env fuel with
  | litInt n =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [exprDepth] at hfuel; omega⟩
    exact ⟨.int n, by simp [eval, normalizeInt_unbounded prof hw n], ValHasType.int n⟩
  | litBool b =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [exprDepth] at hfuel; omega⟩
    exact ⟨.bool b, by simp [eval], ValHasType.bool b⟩
  | litStr s =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [exprDepth] at hfuel; omega⟩
    exact ⟨.str s, by simp [eval], ValHasType.str s⟩
  | var hlk =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [exprDepth] at hfuel; omega⟩
    obtain ⟨v, hveq, hvty⟩ := henv _ _ hlk
    exact ⟨v, by simp [eval, hveq], hvty⟩
  | neg _ ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [exprDepth] at hfuel; omega⟩
    obtain ⟨v, hev, hvty⟩ := ih (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
    cases hvty with
    | int n =>
      exact ⟨.int (-n), by simp [eval, hev, toIntWithProfile, normalizeInt_unbounded prof hw], ValHasType.int (-n)⟩
  | not _ ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [exprDepth] at hfuel; omega⟩
    obtain ⟨v, hev, hvty⟩ := ih (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
    cases hvty with
    | bool b =>
      exact ⟨.bool (!b), by simp [eval, hev, isTruthy_bool], ValHasType.bool (!b)⟩
  | arith hop _ _ ihl ihr =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [exprDepth] at hfuel; omega⟩
    obtain ⟨lv, hlev, hlvty⟩ := ihl (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
    obtain ⟨rv, hrev, hrvty⟩ := ihr (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
    cases hlvty with
    | int a =>
      cases hrvty with
      | int b =>
        rcases hop with rfl | rfl | rfl
        · exact ⟨.int (a + b), by simp [eval, hlev, hrev, toIntWithProfile, normalizeInt_unbounded prof hw], ValHasType.int _⟩
        · exact ⟨.int (a - b), by simp [eval, hlev, hrev, toIntWithProfile, normalizeInt_unbounded prof hw], ValHasType.int _⟩
        · exact ⟨.int (a * b), by simp [eval, hlev, hrev, toIntWithProfile, normalizeInt_unbounded prof hw], ValHasType.int _⟩
  | cmp hop _ _ ihl ihr =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [exprDepth] at hfuel; omega⟩
    obtain ⟨lv, hlev, hlvty⟩ := ihl (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
    obtain ⟨rv, hrev, hrvty⟩ := ihr (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
    cases hlvty with
    | int a =>
      cases hrvty with
      | int b =>
        rcases hop with rfl | rfl
        · exact ⟨.bool (decide (a < b)), by simp [eval, hlev, hrev, toIntWithProfile], ValHasType.bool _⟩
        · exact ⟨.bool (decide (a ≤ b)), by simp [eval, hlev, hrev, toIntWithProfile], ValHasType.bool _⟩
  | eq _ _ ihl ihr =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [exprDepth] at hfuel; omega⟩
    obtain ⟨lv, hlev, _⟩ := ihl (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
    obtain ⟨rv, hrev, _⟩ := ihr (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
    exact ⟨.bool (equalWithProfile prof lv rv), by simp [eval, hlev, hrev], ValHasType.bool _⟩
  | logic hop _ _ ihl ihr =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [exprDepth] at hfuel; omega⟩
    obtain ⟨lv, hlev, hlvty⟩ := ihl (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
    cases hlvty with
    | bool lb =>
      rcases hop with rfl | rfl
      · cases lb
        · exact ⟨.bool false, by simp [eval, hlev, isTruthy_bool], ValHasType.bool false⟩
        · obtain ⟨rv, hrev, hrvty⟩ := ihr (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
          cases hrvty with
          | bool rb =>
            exact ⟨.bool rb, by simp [eval, hlev, hrev, isTruthy_bool], ValHasType.bool rb⟩
      · cases lb
        · obtain ⟨rv, hrev, hrvty⟩ := ihr (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
          cases hrvty with
          | bool rb =>
            exact ⟨.bool rb, by simp [eval, hlev, hrev, isTruthy_bool], ValHasType.bool rb⟩
        · exact ⟨.bool true, by simp [eval, hlev, isTruthy_bool], ValHasType.bool true⟩
  | ite _ _ _ ihc iht ihe =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [exprDepth] at hfuel; omega⟩
    obtain ⟨cv, hcev, hcvty⟩ := ihc (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
    cases hcvty with
    | bool cb =>
      cases cb
      · obtain ⟨ev, heev, hevty⟩ := ihe (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
        exact ⟨ev, by simp [eval, hcev, isTruthy_bool, heev], hevty⟩
      · obtain ⟨tv, htev, htvty⟩ := iht (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
        exact ⟨tv, by simp [eval, hcev, isTruthy_bool, htev], htvty⟩
  | letIn _ _ ihv ihb =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [exprDepth] at hfuel; omega⟩
    obtain ⟨vv, hvev, hvty⟩ := ihv (fuel := f) henv (by simp [exprDepth] at hfuel; omega)
    obtain ⟨bv, hbev, hbty⟩ := ihb (fuel := f) (envWellTyped_cons henv hvty) (by simp [exprDepth] at hfuel; omega)
    exact ⟨bv, by simp [eval, hvev, hbev], hbty⟩

/-- Semantic difference proof: -3 / 2 differs between Python (floorDiv = -2) and C/Go (truncDiv = -1). -/
theorem python_vs_c_neg_div_diff :
    let e := Expr.bin .div (.lit (.int (-3))) (.lit (.int 2))
    eval pythonProfile 4 [] e = .ok (.int (-2)) ∧
    eval cProfile 4 [] e = .ok (.int (-1)) ∧
    eval pythonProfile 4 [] e ≠ eval cProfile 4 [] e := by
  intro e
  have hpy : eval pythonProfile 4 [] e = .ok (.int (-2)) := rfl
  have hc : eval cProfile 4 [] e = .ok (.int (-1)) := rfl
  refine ⟨hpy, hc, ?_⟩
  rw [hpy, hc]
  intro h
  injection h with hval
  injection hval with hint
  omega

theorem division_by_zero_outcome (prof : SemanticProfile) :
    eval prof 4 [] (.bin .div (.lit (.int 1)) (.lit (.int 0))) =
      match prof.divMode with
      | .binary64 => .ok (.infinity false)
      | .sqlite => .ok .none
      | _ => .err .divByZero := by
  have one : normalizeInt prof 1 = .ok (.int 1) := by
    unfold normalizeInt
    cases prof.intWidth <;> rfl
  have zero : normalizeInt prof 0 = .ok (.int 0) := by
    unfold normalizeInt
    cases prof.intWidth <;> rfl
  simp only [eval, one, zero, toIntWithProfile, evalDiv]
  cases prof.divMode <;> rfl

theorem div_by_zero_is_err (prof : SemanticProfile)
    (integerDivision : prof.divMode = .floorDiv ∨ prof.divMode = .truncDiv) :
    eval prof 4 [] (.bin .div (.lit (.int 1)) (.lit (.int 0))) = .err .divByZero := by
  rw [division_by_zero_outcome]
  rcases integerDivision with h | h <;> rw [h]

/-- The result must be representable before applying machine overflow rules.
For example, MIN / -1 on a wrapping machine need not reconstruct MIN. -/
theorem integer_division_reconstructs (prof : SemanticProfile) (a b : Int)
    (nz : b ≠ 0) (integerMode : prof.divMode ≠ .binary64)
    (quotientFits : ∀ q, q = a.fdiv b ∨ q = a.tdiv b → normalizeInt prof q = .ok (.int q))
    (remainderFits : ∀ r, r = a.fmod b ∨ r = a.tmod b → normalizeInt prof r = .ok (.int r)) :
    ∃ q r, evalDiv prof a b = .ok (.int q) ∧ evalMod prof a b = .ok (.int r) ∧
      q * b + r = a := by
  cases mode : prof.divMode with
  | binary64 => exact False.elim (integerMode mode)
  | floorDiv =>
    refine ⟨a.fdiv b, a.fmod b, ?_, ?_, Int.fdiv_mul_add_fmod a b⟩
    · simpa [evalDiv, mode, nz] using quotientFits _ (Or.inl rfl)
    · simpa [evalMod, mode, nz] using remainderFits _ (Or.inl rfl)
  | truncDiv | sqlite =>
    refine ⟨a.tdiv b, a.tmod b, ?_, ?_, Int.tdiv_mul_add_tmod a b⟩
    · simpa [evalDiv, mode, nz] using quotientFits _ (Or.inr rfl)
    · simpa [evalMod, mode, nz, quotientFits _ (Or.inr rfl)] using remainderFits _ (Or.inr rfl)

theorem rust_min_rem_neg_one :
    evalMod rustProfile (-9223372036854775808) (-1) = .err .overflowPanic := by rfl

theorem kotlin_min_rem_neg_one :
    evalMod kotlinProfile (-2147483648) (-1) = .ok (.int 0) := by rfl

theorem false_and_ignores_rhs (prof : SemanticProfile) (env : Env) (lhs rhs : Expr) (fuel : Nat)
    (left : eval prof fuel env lhs = .ok (.bool false)) :
    eval prof (fuel + 1) env (.bin .and lhs rhs) = .ok (.bool false) := by
  simp [eval, left, isTruthy_bool, logicalResult]

theorem true_or_ignores_rhs (prof : SemanticProfile) (env : Env) (lhs rhs : Expr) (fuel : Nat)
    (left : eval prof fuel env lhs = .ok (.bool true)) :
    eval prof (fuel + 1) env (.bin .or lhs rhs) = .ok (.bool true) := by
  simp [eval, left, isTruthy_bool, logicalResult]

theorem mixed_equality (p : SemanticProfile) (env : Env) (l r : Expr)
    (fuel : Nat) (b : Bool) (n : Int)
    (hl : eval p fuel env l = .ok (.bool b)) (hr : eval p fuel env r = .ok (.int n)) :
    let answer := Outcome.ok (.bool (p.boolAsInt && decide (n = if b then 1 else 0)))
    eval p (fuel + 1) env (.bin .eq l r) = answer ∧
    eval p (fuel + 1) env (.bin .eq r l) = answer := by
  simp [eval, hl, hr, equalWithProfile]

theorem logical_selects_operand (p : SemanticProfile) (env : Env) (lhs rhs : Expr)
    (fuel : Nat) (lv rv : Val) (b : Bool) (mode : p.truthiness ≠ .strictBool)
    (left : eval p fuel env lhs = .ok lv) (right : eval p fuel env rhs = .ok rv)
    (truth : isTruthy p.truthiness lv = some b) :
    eval p (fuel + 1) env (.bin .and lhs rhs) = .ok (if b then rv else lv) ∧
    eval p (fuel + 1) env (.bin .or lhs rhs) = .ok (if b then lv else rv) := by
  cases b <;> simp [eval, left, right, truth, logicalResult, logicalRight, mode]

theorem logical_skips_rhs (p : SemanticProfile) (env : Env) (lhs rhs : Expr)
    (fuel : Nat) (lv : Val) (b : Bool) (mode : p.truthiness ≠ .strictBool)
    (left : eval p fuel env lhs = .ok lv) (truth : isTruthy p.truthiness lv = some b) :
    eval p (fuel + 1) env (.bin (if b then .or else .and) lhs rhs) = .ok lv := by
  cases b <;> simp [eval, left, mode, truth, logicalResult]

theorem ecma_logical_selects_operand (p : SemanticProfile) (env : Env) (lhs rhs : Expr)
    (fuel : Nat) (lv rv : Val) (b : Bool) (mode : p.truthiness = .ecmascript)
    (left : eval p fuel env lhs = .ok lv) (right : eval p fuel env rhs = .ok rv)
    (truth : isTruthy .ecmascript lv = some b) :
    eval p (fuel + 1) env (.bin .and lhs rhs) = .ok (if b then rv else lv) ∧
    eval p (fuel + 1) env (.bin .or lhs rhs) = .ok (if b then lv else rv) := by
  exact logical_selects_operand p env lhs rhs fuel lv rv b (by simp [mode]) left right (by rwa [mode])

theorem ecma_skips_rhs (p : SemanticProfile) (env : Env) (lhs rhs : Expr)
    (fuel : Nat) (lv : Val) (b : Bool) (mode : p.truthiness = .ecmascript)
    (left : eval p fuel env lhs = .ok lv) (truth : isTruthy .ecmascript lv = some b) :
    eval p (fuel + 1) env (.bin (if b then .or else .and) lhs rhs) = .ok lv := by
  cases b <;> simp [eval, left, mode, truth, logicalResult]

theorem short_circuit_avoids_unbound (prof : SemanticProfile) :
    eval prof 4 [] (.bin .and (.lit (.bool false)) (.var "missing")) = .ok (.bool false) := by
  cases prof with
  | mk id dm iw om tm ba =>
    cases tm <;> rfl

theorem out_of_fuel_is_err (prof : SemanticProfile) (env : Env) (e : Expr) :
    eval prof 0 env e = .err .outOfFuel := rfl

theorem bidirectional_excludes_both_error_witness :
    let bad := Expr.var "missing"
    ¬ BidirectionalEquiv pythonProfile rubyProfile 4 bad bad := by
  intro bad h
  obtain ⟨v, hv, _⟩ := h []
  simp [bad, eval, lookupEnv] at hv

theorem typed_run_equivalent {prof : SemanticProfile} (hw : prof.intWidth = .unbounded)
    {ctx : TyCtx} {e : Expr} {ty : Ty} {fuel : Nat} {domain : List Env}
    (ht : HasType ctx e ty) (hne : domain ≠ [])
    (henv : ∀ env, env ∈ domain → EnvWellTyped ctx env) (hfuel : exprDepth e ≤ fuel) :
    EquivalentOn domain (fun v => ValHasType v ty)
      (runBehavior prof fuel e) (runBehavior prof fuel e) := by
  suffices h : RefinesOn domain (fun v => ValHasType v ty)
      (runBehavior prof fuel e) (runBehavior prof fuel e) from ⟨h, h⟩
  refine ⟨hne, ?_⟩
  intro env member
  obtain ⟨v, result, typed⟩ := eval_well_typed_sound hw ht (henv env member) hfuel
  refine ⟨⟨_, rfl⟩, fun _ h => h, ?_⟩
  intro o seen
  unfold runBehavior at seen
  rw [result] at seen
  exact ⟨v, seen.symm, typed⟩

/-- Removing the depth bound from eval_well_typed_sound gives a false claim,
even with a well-typed environment and an unbounded profile. -/
theorem soundness_without_fuel_bound_is_false :
    ¬ (∀ (prof : SemanticProfile) (ctx : TyCtx) (env : Env) (e : Expr) (ty : Ty) (fuel : Nat),
      prof.intWidth = .unbounded → HasType ctx e ty → EnvWellTyped ctx env →
      ∃ v, eval prof fuel env e = .ok v ∧ ValHasType v ty) := by
  intro unsound
  obtain ⟨v, result, _⟩ := unsound pythonProfile [] [] (.lit (.int 0)) .int 0
    rfl (.litInt 0) (by simp [EnvWellTyped, lookupTy])
  cases result

theorem empty_domain_rejected (valid : Val → Prop) (src dst : Behavior) :
    ¬ RefinesOn [] valid src dst := fun h => h.1 rfl

theorem fuel_required (prof : SemanticProfile) (e : Expr) (valid : Val → Prop) :
    ¬ RefinesOn [[]] valid (runBehavior prof 0 e) (runBehavior prof 0 e) :=
  rejects_failed_run (env := []) (o := .exhausted) (by simp) rfl (by intro v h; cases h)

theorem shared_error_rejected (valid : Val → Prop) :
    let bad := runBehavior pythonProfile 1 (.var "x")
    ¬ RefinesOn [[]] valid bad bad := by
  intro bad
  exact rejects_failed_run (env := []) (o := .raised .unboundVar) (by simp) rfl
    (by intro v h; cases h)

theorem wrong_type_rejected :
    let bad := runBehavior pythonProfile 1 (.lit (.bool true))
    ¬ RefinesOn [[]] (fun v => ValHasType v .int) bad bad := by
  intro bad h
  obtain ⟨v, eq, typed⟩ := (h.2 [] (by simp)).2.2 (.returned (.bool true)) rfl
  cases eq
  cases typed

theorem divergence_rejected (valid : Val → Prop) (dst : Behavior) :
    ¬ RefinesOn [[]] valid (fun _ o => o = .diverged) dst :=
  rejects_failed_run (env := []) (o := .diverged) (by simp) rfl (by intro v h; cases h)

theorem refinement_is_strict :
    let choices : Behavior := fun _ o => o = .returned (.int 0) ∨ o = .returned (.int 1)
    let zero : Behavior := fun _ o => o = .returned (.int 0)
    RefinesOn [[]] (fun _ => True) choices zero ∧
      ¬ EquivalentOn [[]] (fun _ => True) choices zero := by
  intro choices zero
  constructor
  · refine ⟨by simp, fun _ _ => ⟨⟨_, rfl⟩, fun _ h => Or.inl h, ?_⟩⟩
    intro o ho
    rcases ho with h | h <;> exact ⟨_, h, trivial⟩
  · intro h
    have eq := (h.2.2 [] (by simp)).2.1 (.returned (.int 1)) (Or.inr rfl)
    change Observation.returned (.int 1) = .returned (.int 0) at eq
    simp at eq

end ML50
