import ML50.Functional

namespace ML50.Functional.Haskell

inductive Width where
  | machine | arbitrary
  deriving DecidableEq, Repr

inductive Policy where
  | bottom
  | score (x : Option Int)
  | eitherOf (a b : Policy)
  | branch (p : Bool) (a b : Policy)
  deriving Repr

def wrap (x : Int) : Int := (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808

def qualifies (w : Width) (x : Int) : Bool :=
  match w with
  | .machine => decide (9 < wrap (wrap x + 1))
  | .arbitrary => decide (9 < x + 1)

def evalPolicy (w : Width) : Policy → Option Bool
  | .bottom => none
  | .score x => x.map (qualifies w)
  | .branch p a b => if p then evalPolicy w a else evalPolicy w b
  | .eitherOf a b =>
    match evalPolicy w a with
    | some false => evalPolicy w b
    | other => other

def leaves : Policy → List (Option Int)
  | .bottom => [none]
  | .score x => [x]
  | .branch p a b => if p then leaves a else leaves b
  | .eitherOf a b => leaves a ++ leaves b

def demand (w : Width) : List (Option Int) → Option Bool
  | [] => some false
  | none :: _ => none
  | some x :: xs => if qualifies w x then some true else demand w xs

theorem appendRule (w : Width) (xs ys : List (Option Int)) :
    demand w (xs ++ ys) = match demand w xs with
    | some false => demand w ys
    | other => other := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => rfl
    | some n => cases e : qualifies w n <;> simp [demand,e,ih]

theorem linearize (w : Width) (t : Policy) :
    evalPolicy w t = demand w (leaves t) := by
  induction t with
  | bottom => rfl
  | score x =>
    cases x with
    | none => rfl
    | some n => cases e : qualifies w n <;> simp [evalPolicy,leaves,demand,e]
  | branch p a b ha hb => cases p <;> simp [evalPolicy,leaves,ha,hb]
  | eitherOf a b ha hb => simp only [evalPolicy,leaves,appendRule,ha,hb]

theorem lazyOr (w : Width) (a b : Policy) (h : evalPolicy w a = some true) :
    evalPolicy w (.eitherOf a b) = some true := by simp [evalPolicy,h]

theorem forced (w : Width) (b : Policy) :
    evalPolicy w (.eitherOf .bottom b) = none := rfl

theorem bounded (x : Int) : -9223372036854775808 ≤ wrap x ∧ wrap x ≤ 9223372036854775807 := by
  unfold wrap
  omega

theorem widthDifference :
    qualifies .machine 9223372036854775807 = false ∧
    qualifies .arbitrary 9223372036854775807 = true := by decide

def emit : String := String.intercalate "\n" [
  "module Policy (Policy(..), Points(..), decide) where",
  "",
  "data Policy a = Score a | EitherOf (Policy a) (Policy a)",
  "              | Branch Bool (Policy a) (Policy a)",
  "",
  "class Points a where",
  "  qualifies :: a -> Bool",
  "",
  "instance Points Int where",
  "  qualifies x = 10 <= x + 1",
  "",
  "instance Points Integer where",
  "  qualifies x = 10 <= x + 1",
  "",
  "decide :: Points a => Policy a -> Bool",
  "decide (Score x) = qualifies x",
  "decide (EitherOf a b) = decide a || decide b",
  "decide (Branch p a b) = if p then decide a else decide b"]

end ML50.Functional.Haskell
