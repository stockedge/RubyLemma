import Std
namespace GenEvalNestedException

inductive Op where
  | add | sub | mul | quot | rem

def applyOp : Op -> Int -> Int -> Option Int
  | .add, x, y => some (x + y)
  | .sub, x, y => some (x - y)
  | .mul, x, y => some (x * y)
  | .quot, x, y =>
      if y = 0 then none
      else some (if y < 0 then (-x) / (-y) else x / y)
  | .rem, x, y =>
      if y = 0 then none
      else some (if y < 0 then -((-x) % (-y)) else x % y)

inductive Rel where
  | lt | le | gt | ge | eq

inductive Expr where
  | var (idx : Nat)
  | lit (n : Int)
  | bin (op : Op) (l r : Expr)

abbrev Env := Nat -> Int

def evalExpr : Env -> Expr -> Option Int
  | env, .var idx => some (env idx)
  | _, .lit n => some n
  | env, .bin op l r =>
      match evalExpr env l with
      | none => none
      | some x =>
          match evalExpr env r with
          | none => none
          | some y => applyOp op x y

inductive Ins where
  | load (idx : Nat)
  | push (n : Int)
  | calc (op : Op)

def emit : Expr -> List Ins
  | .var idx => [.load idx]
  | .lit n => [.push n]
  | .bin op l r => emit l ++ emit r ++ [.calc op]

inductive EvalResult where
  | zeroDivision
  | invalid
  | stack (xs : List Int)

def run : Env -> List Ins -> List Int -> EvalResult
  | _, [], s => .stack s
  | env, .load idx :: rest, s => run env rest (env idx :: s)
  | env, .push n :: rest, s => run env rest (n :: s)
  | env, .calc op :: rest, y :: x :: s =>
      match applyOp op x y with
      | none => .zeroDivision
      | some z => run env rest (z :: s)
  | _, .calc _ :: _, _ => .invalid

theorem emit_preserve_aux (env : Env) (e : Expr) (tail : List Ins) (s : List Int) :
    run env (emit e ++ tail) s =
      match evalExpr env e with
      | none => .zeroDivision
      | some n => run env tail (n :: s) := by
  induction e generalizing tail s with
  | var idx => simp [emit, evalExpr, run]
  | lit n => simp [emit, evalExpr, run]
  | bin op l r ihl ihr =>
      simp only [emit, List.append_assoc, ihl, evalExpr]
      cases evalExpr env l with
      | none => rfl
      | some x =>
          simp only [ihr]
          cases evalExpr env r with
          | none => rfl
          | some y => rfl

theorem emit_preserve (env : Env) (e : Expr) :
    run env (emit e) [] =
      match evalExpr env e with
      | none => .zeroDivision
      | some n => .stack [n] := by
  simpa [run] using emit_preserve_aux env e [] []

inductive OuterOutcome where
  | value (n : Int)
  | zeroDivision
  | invalid

abbrev Handlers := List (Bool × Int)

def dispatch : Handlers -> OuterOutcome
  | [] => .zeroDivision
  | (true, fallback) :: _ => .value fallback
  | (false, _) :: rest => dispatch rest

def evalCandidate (env : Env) (e : Expr) : OuterOutcome :=
  match evalExpr env e with
  | none => .zeroDivision
  | some n => .value n

def EnsureNormal (env : Env) : Option Expr -> Prop
  | none => True
  | some f => exists n, evalExpr env f = some n

def evalEnsure (env : Env) (ensureExpr : Option Expr) (prior : OuterOutcome) : OuterOutcome :=
  match ensureExpr with
  | none => prior
  | some f =>
      match evalExpr env f with
      | none => .zeroDivision
      | some _ => prior

def evalOuter (env : Env) (cond : Bool) (cTrue cFalse : Expr) (hs : Handlers)
    (elseExpr : Option Expr) (ensureExpr : Option Expr) : OuterOutcome :=
  evalEnsure env ensureExpr <|
    match evalCandidate env (if cond then cTrue else cFalse) with
    | .zeroDivision => dispatch hs
    | .value n =>
        match elseExpr with
        | none => .value n
        | some e => evalCandidate env e
    | .invalid => .invalid

def execCandidate (env : Env) (e : Expr) : OuterOutcome :=
  match run env (emit e) [] with
  | .zeroDivision => .zeroDivision
  | .stack [n] => .value n
  | _ => .invalid

def execEnsure (env : Env) (ensureExpr : Option Expr) (prior : OuterOutcome) : OuterOutcome :=
  match ensureExpr with
  | none => prior
  | some f =>
      match run env (emit f) [] with
      | .zeroDivision => .zeroDivision
      | .stack [_] => prior
      | _ => .invalid

def execOuter (env : Env) (cond : Bool) (cTrue cFalse : Expr) (hs : Handlers)
    (elseExpr : Option Expr) (ensureExpr : Option Expr) : OuterOutcome :=
  execEnsure env ensureExpr <|
    match execCandidate env (if cond then cTrue else cFalse) with
    | .zeroDivision => dispatch hs
    | .value n =>
        match elseExpr with
        | none => .value n
        | some e => execCandidate env e
    | .invalid => .invalid

theorem eval_inner_zero_caught_by_outer_rescue
    (env : Env) (cond : Bool) (cTrue cFalse : Expr) (fallback : Int)
    (rest : Handlers) (elseExpr : Option Expr) (ensureExpr : Option Expr)
    (hInner : evalCandidate env (if cond then cTrue else cFalse) = .zeroDivision)
    (hEnsure : EnsureNormal env ensureExpr) :
    evalOuter env cond cTrue cFalse ((true, fallback) :: rest) elseExpr ensureExpr =
      .value fallback := by
  unfold evalOuter
  rw [hInner]
  cases ensureExpr with
  | none => simp [evalEnsure, dispatch]
  | some f =>
      simp only [EnsureNormal] at hEnsure
      rcases hEnsure with ⟨n, hn⟩
      simp [evalEnsure, dispatch, hn]

def NoMatching (hs : Handlers) : Prop :=
  forall (b : Bool) (v : Int), (b, v) ∈ hs -> b = false

theorem dispatch_no_matching (hs : Handlers) (h : NoMatching hs) :
    dispatch hs = .zeroDivision := by
  induction hs with
  | nil => rfl
  | cons entry rest ih =>
      cases entry with
      | mk b v =>
          have hb : b = false := h b v (by simp)
          rw [hb]
          simp only [dispatch]
          exact ih (fun b' v' hm => h b' v' (by simp [hm]))

theorem eval_inner_uncaught_propagates
    (env : Env) (cond : Bool) (cTrue cFalse : Expr) (hs : Handlers)
    (elseExpr : Option Expr) (ensureExpr : Option Expr)
    (hInner : evalCandidate env (if cond then cTrue else cFalse) = .zeroDivision)
    (hNoMatch : NoMatching hs) (hEnsure : EnsureNormal env ensureExpr) :
    evalOuter env cond cTrue cFalse hs elseExpr ensureExpr = .zeroDivision := by
  unfold evalOuter
  rw [hInner, dispatch_no_matching hs hNoMatch]
  cases ensureExpr with
  | none => rfl
  | some f =>
      simp only [EnsureNormal] at hEnsure
      rcases hEnsure with ⟨n, hn⟩
      simp [evalEnsure, hn]

theorem eval_outer_else_runs_only_when_eval_normal
    (env : Env) (cond : Bool) (cTrue cFalse : Expr) (hs : Handlers)
    (elseExpr : Expr) (ensureExpr : Option Expr) (n : Int)
    (hInner : evalCandidate env (if cond then cTrue else cFalse) = .value n)
    (hEnsure : EnsureNormal env ensureExpr) :
    evalOuter env cond cTrue cFalse hs (some elseExpr) ensureExpr =
      evalCandidate env elseExpr := by
  unfold evalOuter
  rw [hInner]
  cases ensureExpr with
  | none => rfl
  | some f =>
      simp only [EnsureNormal] at hEnsure
      rcases hEnsure with ⟨m, hm⟩
      simp [evalEnsure, hm]

theorem eval_outer_ensure_overrides_inner_and_rescue
    (env : Env) (cond : Bool) (cTrue cFalse : Expr) (hs : Handlers)
    (elseExpr : Option Expr) (f : Expr) (hFinal : evalExpr env f = none) :
    evalOuter env cond cTrue cFalse hs elseExpr (some f) = .zeroDivision := by
  simp [evalOuter, evalEnsure, hFinal]

theorem execCandidate_eq (env : Env) (e : Expr) :
    execCandidate env e = evalCandidate env e := by
  unfold execCandidate evalCandidate
  rw [emit_preserve env e]
  cases evalExpr env e <;> rfl

theorem execEnsure_correct (env : Env) (ensureExpr : Option Expr) (prior : OuterOutcome) :
    execEnsure env ensureExpr prior = evalEnsure env ensureExpr prior := by
  cases ensureExpr with
  | none => rfl
  | some f =>
      simp only [execEnsure, evalEnsure]
      rw [emit_preserve env f]
      cases evalExpr env f <;> rfl

theorem selected_candidate_nested_correspondence
    (env : Env) (cond : Bool) (cTrue cFalse : Expr) (hs : Handlers)
    (elseExpr : Option Expr) (ensureExpr : Option Expr) :
    execOuter env cond cTrue cFalse hs elseExpr ensureExpr =
      evalOuter env cond cTrue cFalse hs elseExpr ensureExpr := by
  unfold execOuter evalOuter
  rw [execEnsure_correct, execCandidate_eq]
  cases evalCandidate env (if cond then cTrue else cFalse) with
  | zeroDivision => rfl
  | invalid => rfl
  | value n =>
      dsimp only
      cases elseExpr with
      | none => rfl
      | some e =>
          dsimp only
          rw [execCandidate_eq]

end GenEvalNestedException
