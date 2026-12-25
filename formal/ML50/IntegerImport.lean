import ML50.Core

namespace ML50.IntegerImport

/-- Resolved integer expressions, before translation into the dynamic IR. -/
inductive Op where
  | add | sub | mul

inductive Source where
  | number (n : Int)
  | param (name : String)
  | neg (arg : Source)
  | apply (op : Op) (left right : Source)

def Op.compute : Op → Int → Int → Int
  | .add => Int.add
  | .sub => Int.sub
  | .mul => Int.mul

def Source.value (ρ : String → Int) : Source → Int
  | .number n => n
  | .param x => ρ x
  | .neg a => -(a.value ρ)
  | .apply op a b => op.compute (a.value ρ) (b.value ρ)

def Op.lower : Op → BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul

def Source.lower : Source → Expr
  | .number n => .lit (.int n)
  | .param x => .var x
  | .neg a => .neg a.lower
  | .apply op a b => .bin op.lower a.lower b.lower

def Fits (p : SemanticProfile) (n : Int) : Prop :=
  match intBounds p.intWidth with
  | none => True
  | some (lo, hi) => lo ≤ n ∧ n ≤ hi

/-- Check intermediates as well as the result. No target evaluation premise. -/
def Source.Safe (p : SemanticProfile) (ρ : String → Int) (env : Env) : Source → Prop
  | .number n => Fits p n
  | .param x => lookupEnv env x = some (.int (ρ x)) ∧ Fits p (ρ x)
  | .neg a => a.Safe p ρ env ∧ Fits p (-(a.value ρ))
  | .apply op a b => a.Safe p ρ env ∧ b.Safe p ρ env ∧ Fits p (op.compute (a.value ρ) (b.value ρ))

def Source.depth : Source → Nat
  | .number _ | .param _ => 1
  | .neg a => a.depth + 1
  | .apply _ a b => max a.depth b.depth + 1

theorem normalize (p : SemanticProfile) (n : Int) (h : Fits p n) :
    normalizeInt p n = .ok (.int n) := by
  unfold Fits at h
  unfold normalizeInt
  cases e : intBounds p.intWidth with
  | none => rfl
  | some bounds =>
    cases bounds
    rw [e] at h
    exact ite_eq_left h

theorem sound (p : SemanticProfile) (ρ : String → Int) (env : Env) (s : Source)
    (safe : s.Safe p ρ env) (fuel : Nat) (enough : s.depth ≤ fuel) :
    eval p fuel env s.lower = .ok (.int (s.value ρ)) := by
  induction s generalizing fuel with
  | number n =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 enough)
    | succ f => exact normalize p n safe
  | param x =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 enough)
    | succ f => simp only [Source.lower, Source.value, eval, safe.1]
  | neg a ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero a.depth enough)
    | succ f =>
      have ha := ih safe.1 f (Nat.le_of_succ_le_succ enough)
      simp only [Source.lower, Source.value, eval, ha, toIntWithProfile]
      exact normalize p _ safe.2
  | apply op a b ia ib =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ enough)
    | succ f =>
      have h : max a.depth b.depth ≤ f := Nat.le_of_succ_le_succ enough
      have ha := ia safe.1 f (Nat.le_trans (Nat.le_max_left _ _) h)
      have hb := ib safe.2.1 f (Nat.le_trans (Nat.le_max_right _ _) h)
      have hn := normalize p _ safe.2.2
      cases op <;> simp only [Source.lower, Source.value, Op.lower, eval, ha, hb, toIntWithProfile] <;>
        exact hn

theorem ruby_sound (ρ : String → Int) (env : Env) (s : Source)
    (safe : s.Safe rubyProfile ρ env) (fuel : Nat) (enough : s.depth ≤ fuel) :
    eval rubyProfile fuel env s.lower = .ok (.int (s.value ρ)) :=
  sound rubyProfile ρ env s safe fuel enough

theorem python_sound (ρ : String → Int) (env : Env) (s : Source)
    (safe : s.Safe pythonProfile ρ env) (fuel : Nat) (enough : s.depth ≤ fuel) :
    eval pythonProfile fuel env s.lower = .ok (.int (s.value ρ)) :=
  sound pythonProfile ρ env s safe fuel enough

theorem go_sound (ρ : String → Int) (env : Env) (s : Source)
    (safe : s.Safe goProfile ρ env) (fuel : Nat) (enough : s.depth ≤ fuel) :
    eval goProfile fuel env s.lower = .ok (.int (s.value ρ)) :=
  sound goProfile ρ env s safe fuel enough

theorem typescript_sound (ρ : String → Int) (env : Env) (s : Source)
    (safe : s.Safe tsProfile ρ env) (fuel : Nat) (enough : s.depth ≤ fuel) :
    eval tsProfile fuel env s.lower = .ok (.int (s.value ρ)) :=
  sound tsProfile ρ env s safe fuel enough

end ML50.IntegerImport
