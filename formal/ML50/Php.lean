import ML50.ExtendedIR

namespace ML50.ExtendedIR.Php

structure Plan where
  original : Int
  one : Int
  padded : Int
  zero : Int
  deriving DecidableEq

def checked : Plan := ⟨99, 7, 11, 3⟩

inductive Token where
  | null | intZero | strZero | intOne | strOne | padded | empty | other
  deriving DecidableEq, Inhabited

inductive Key where
  | intOne | strOne | padded | intZero | strZero | other
  deriving DecidableEq, Inhabited

def looseNull : Token → Bool
  | .null | .intZero | .empty => true
  | _ => false

def strictNull : Token → Bool
  | .null => true
  | _ => false

def status : Token → String
  | .null => "missing"
  | .intZero | .strZero => "revoked"
  | .intOne => "allow"
  | _ => "denied"

def lookup (p : Plan) : Key → Option Int
  | .intOne | .strOne => some p.one
  | .intZero | .strZero => some p.zero
  | .padded => some p.padded
  | .other => none

def charge (base : Option Int) (extra : Int) : String :=
  match base with
  | none => "type-error"
  | some n =>
    if n + extra > 9223372036854775807 then "overflow"
    else "paid:" ++ toString (n + extra)

def authorize (p : Plan) (base : Option Int) (t : Token) (k : Key) : String :=
  if status t = "allow" then
    match lookup p k with
    | none => "unpriced"
    | some v => charge base v
  else status t

theorem null_difference (t : Token) :
    (looseNull t = true ∧ strictNull t = false) ↔ t = .intZero ∨ t = .empty := by
  cases t <;> decide

theorem strict_identity (t : Token) : status t = "allow" ↔ t = .intOne := by
  cases t <;> decide

theorem key_collision (p : Plan) :
    lookup p .strOne = lookup p .intOne ∧ lookup p .strOne = some p.one := ⟨rfl,rfl⟩

theorem leading_zero : lookup checked .padded ≠ lookup checked .strOne := by decide

theorem strict_caller (p : Plan) (k : Key) (v : Int) (h : lookup p k = some v) :
    authorize p none .intOne k = "type-error" := by simp [authorize, status, h, charge]

theorem safe_sum (a v : Int) (h : a ≤ 9223372036854775807 - v) :
    charge (some a) v = "paid:" ++ toString (a + v) := by
  have hn : ¬ a + v > 9223372036854775807 := by omega
  simp [charge, hn]

theorem promoted_sum (a v : Int) (h : 9223372036854775807 - v < a) :
    charge (some a) v = "overflow" := by
  have hi : a + v > 9223372036854775807 := by omega
  simp [charge, hi]

theorem no_underflow (a v : Int) (k : Key) (h : lookup checked k = some v)
    (lo : -9223372036854775808 ≤ a) : -9223372036854775808 ≤ a + v := by
  cases k <;> simp [checked, lookup] at h <;> omega

def emit (p : Plan) (_ : p = checked) : String :=
  "<?php\ndeclare(strict_types=1);\n" ++
  "function validRow($b,$t,$k):bool { return (is_int($b)||in_array($b,['10',10.0,null,true],true)) && " ++
  "in_array($t,[null,0,'0',1,'1','01','',2,'abc'],true) && in_array($k,[1,'1','01',0,'0','+1','00',2],true); }\n" ++
  "function charge(int $base,int $extra):int { return $extra+$base; }\n" ++
  "function compareToken(int|string|null $t):string { return (int)(null==$t).':'.(int)(null===$t); }\n" ++
  "function authorize(mixed $b,int|string|null $t,int|string $k):string {\n" ++
  "if (is_null($t)) return 'missing'; if (0==$t) return 'revoked'; if (1!==$t) return 'denied';\n" ++
  "$fees=[1=>" ++ toString p.one ++ ",'01'=>" ++ toString p.padded ++ ",0=>" ++ toString p.zero ++ "];\n" ++
  "return isset($fees[$k]) ? 'paid:'.charge($b,$fees[$k]) : 'unpriced'; }\n"

end ML50.ExtendedIR.Php
