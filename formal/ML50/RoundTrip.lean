import ML50.ExtendedIR

namespace ML50.RoundTrip

structure Args where
  unit : Fin 32
  qty : { n : Nat // 0 < n }
  within : qty.val ≤ unit.val

inductive Reject where
  | nullInput | wrongType | range | predicate | resource | unsupported | failure
  deriving DecidableEq, Repr

def guardArgs (u q : Val) : Except Reject Args :=
  match u, q with
  | .none, _ | _, .none => .error .nullInput
  | .int a, .int b =>
    if a < 0 ∨ b < 0 then .error .range
    else if hu : a.toNat < 32 then
      if hq : 0 < b.toNat then
        if hp : b.toNat ≤ a.toNat then .ok ⟨⟨a.toNat,hu⟩,⟨b.toNat,hq⟩,hp⟩
        else .error .predicate
      else .error .predicate
    else .error .range
  | _, _ => .error .wrongType

theorem guard_complete (a : Args) :
    guardArgs (.int a.unit.val) (.int a.qty.val) = .ok a := by
  rcases a with ⟨⟨u,hu⟩,⟨q,hq⟩,hp⟩
  change q ≤ u at hp
  simp [guardArgs, hu, hq, hp]

theorem guard_sound (u q : Val) (a : Args) (ok : guardArgs u q = .ok a) :
    u = .int a.unit.val ∧ q = .int a.qty.val := by
  unfold guardArgs at ok
  split at ok <;> try contradiction
  repeat split at ok <;> try contradiction
  injection ok with eq
  subst a
  simp <;> omega

inductive Term where
  | unit | qty | const (n : Int)
  | add (a b : Term) | mul (a b : Term)
  deriving DecidableEq, Repr

def lower : Term → Expr
  | .unit => .var "unit"
  | .qty => .var "qty"
  | .const n => .lit (.int n)
  | .add a b => .bin .add (lower a) (lower b)
  | .mul a b => .bin .mul (lower a) (lower b)

def liftTerm : Expr → Option Term
  | .var "unit" => some .unit
  | .var "qty" => some .qty
  | .lit (.int n) => some (.const n)
  | .bin .add a b => do return .add (← liftTerm a) (← liftTerm b)
  | .bin .mul a b => do return .mul (← liftTerm a) (← liftTerm b)
  | _ => none

theorem lean_roundtrip (t : Term) : liftTerm (lower t) = some t := by
  induction t <;> simp [lower, liftTerm, *]

theorem source_roundtrip (e : Expr) (t : Term) (h : liftTerm e = some t) : lower t = e := by
  induction e generalizing t with
  | var s =>
    unfold liftTerm at h
    split at h <;> simp_all <;> subst t <;> rfl
  | lit v =>
    cases v <;> simp [liftTerm] at h
    subst t; rfl
  | bin op a b ia ib =>
    cases op <;> simp [liftTerm] at h
    all_goals
      cases ha : liftTerm a <;> cases hb : liftTerm b <;> simp [ha,hb] at h
      subst t
      simp [lower, ia _ ha, ib _ hb]
  | _ => simp [liftTerm] at h

def env (a : Args) : Env := [("unit", .int a.unit.val), ("qty", .int a.qty.val)]

theorem preserve_forward (t : Term) (p : SemanticProfile) (fuel : Nat) (a : Args) :
    (liftTerm (lower t)).map (fun v => eval p fuel (env a) (lower v)) =
      some (eval p fuel (env a) (lower t)) := by rw [lean_roundtrip]; rfl

theorem preserve_reverse (e : Expr) (t : Term) (h : liftTerm e = some t)
    (p : SemanticProfile) (fuel : Nat) (a : Args) :
    eval p fuel (env a) (lower t) = eval p fuel (env a) e := by rw [source_roundtrip e t h]

def forward : Term := .mul (.add .unit (.const 3)) .qty

def encode : Term → String
  | .unit => "unit"
  | .qty => "qty"
  | .const n => toString n
  | .add a b => encode a ++ " " ++ encode b ++ " add"
  | .mul a b => encode a ++ " " ++ encode b ++ " mul"

def ingest (tokens : List String) (stack : List Expr := []) : Option Expr :=
  match tokens, stack with
  | [], [e] => some e
  | [], _ => none
  | "unit" :: ts, es => ingest ts (.var "unit" :: es)
  | "qty" :: ts, es => ingest ts (.var "qty" :: es)
  | "add" :: ts, b :: a :: es => ingest ts (.bin .add a b :: es)
  | "mul" :: ts, b :: a :: es => ingest ts (.bin .mul a b :: es)
  | x :: ts, es => do ingest ts (.lit (.int (← x.toInt?)) :: es)

theorem reject_prop_reference : liftTerm (.var "within") = none := by decide
theorem reject_nullable : liftTerm (.lit .none) = none := by decide
theorem reject_division (a b : Expr) : liftTerm (.bin .div a b) = none := rfl
theorem insufficient_fuel (a : Args) (p : SemanticProfile) (t : Term) :
    eval p 0 (env a) (lower t) = .err .outOfFuel := rfl

end ML50.RoundTrip
