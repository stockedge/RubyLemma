import Rails.GenLocals

namespace GenHelper
open GenLocals

-- Argument loads are in instruction order, with the last value on top.
def pushArgs (env : Env) : List Nat → List Int → List Int
  | [], st => st
  | i :: rest, st => pushArgs env rest (env i :: st)

theorem pushArgs_order (env : Env) (slots : List Nat) (st : List Int) :
    pushArgs env slots st = (slots.map env).reverse ++ st := by
  induction slots generalizing st with
  | nil => rfl
  | cons i rest ih => simp [pushArgs, ih]

def frame (args : List Int) : Env := fun i => args.getD i 0

-- The receiver and target have already been resolved in this model.
def runCall (slots : List Nat) (body tail : List Op) (env : Env) : Option (Env × Int) :=
  match exec 0 body (frame (pushArgs env slots []).reverse) [] with
  | none => none
  | some (_, result) => exec 0 tail env [result]

def sourceCall (slots : List Nat) (p : Program) (rhs : Expr) (cmp : Cmp)
    (env : Env) : Env × Int :=
  let value := (denote p (frame (slots.map env))).2
  (env, if cmp.test value (eval env rhs) then 1 else 0)

theorem call_preserves (slots : List Nat) (p : Program) (rhs : Expr) (cmp : Cmp)
    (env : Env) :
    runCall slots (lower p) (emit rhs [.compare cmp]) env =
      some (sourceCall slots p rhs cmp env) := by
  unfold runCall
  rw [pushArgs_order, List.append_nil, List.reverse_reverse, preserves]
  simp only [emit_correct, sourceCall, exec]

def relay (slots : List Nat) (body : Env → Option (Env × Int)) (env : Env) :=
  match body (frame (pushArgs env slots []).reverse) with
  | none => none
  | some (_, result) => some (env, result)

theorem relay_preserves (slots : List Nat) (body : Env → Option (Env × Int))
    (spec : Env → Env × Int) (h : ∀ s, body s = some (spec s)) (env : Env) :
    relay slots body env = some (env, (spec (frame (slots.map env))).2) := by
  unfold relay
  rw [pushArgs_order, List.append_nil, List.reverse_reverse, h]

def stored (slots : List Nat) (p : Program) (i : Nat) (rhs : Expr) (cmp : Cmp)
    (env : Env) : Env × Int :=
  let value := (denote p (frame (slots.map env))).2
  let updated := put env i value
  (updated, if cmp.test value (eval updated rhs) then 1 else 0)

theorem stored_preserves (slots : List Nat) (p : Program) (i : Nat) (rhs : Expr)
    (cmp : Cmp) (env : Env) :
    runCall slots (lower p) (.store i :: .load i :: emit rhs [.compare cmp]) env =
      some (stored slots p i rhs cmp env) := by
  unfold runCall
  rw [pushArgs_order, List.append_nil, List.reverse_reverse, preserves]
  simp only [exec, emit_correct, stored, put, ite_true]

end GenHelper
