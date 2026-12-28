import Std

namespace GuardVM

inductive Value where
  | num (x : Int)
  | flag (p : Prop)
  | bytes (s : List UInt8)
  | interval (lo hi : Option Int) (exclusive : Bool)
  | receiver
  | unset

inductive Op where
  | push (v : Value)
  | load (slot : Nat)
  | store (slot : Nat)
  | copy (depth : Nat)
  | pop
  | jump (dst : Nat)
  | branch (positive : Bool) (dst : Nat)
  | dispatch (table : List (Prod Int Nat)) (other : Nat)
  | plus | minus | mul | quot | rem
  | cmp (rel : Int -> Int -> Prop)
  | neg | magnitude | successor | predecessor | complement | negate | positive
  | member
  | stringify
  | finishString
  | concat (count : Nat)
  | invoke
  | leave

def inside (x : Int) (lo hi : Option Int) (ex : Bool) : Prop :=
  match lo, hi with
  | some a, some b => a <= x /\ (if ex then x < b else x <= b)
  | some a, none => a <= x
  | none, some b => if ex then x < b else x <= b
  | none, none => True

def collect : Nat -> List Value -> List UInt8 -> Option (Prod (List Value) (List UInt8))
  | 0, s, acc => some (s, acc)
  | n+1, .bytes b :: s, acc => collect n s (b ++ acc)
  | _, _, _ => none

-- A hint selects a successor, never the predicate or target address.
def replay (code : List Op) : Nat -> Nat -> List Nat -> List Value -> List Value ->
    Prop -> Option (Prod Prop (List UInt8))
  | 0, _, _, _, _, _ => none
  | fuel+1, pc, hints, locals, stack, path =>
    let next := replay code fuel (pc+1) hints
    match code[pc]?, stack with
    | some (.push v), s => next locals (v::s) path
    | some (.load i), s =>
      match locals[i]? with
      | some v => next locals (v::s) path
      | none => none
    | some (.store i), v::s => next (locals.set i v) s path
    | some (.copy n), s =>
      match s[n]? with
      | some v => next locals (v::s) path
      | none => none
    | some .pop, _::s => next locals s path
    | some (.jump dst), s => replay code fuel dst hints locals s path
    | some (.branch pos dst), .flag p::s =>
      let q := if pos then p else Not p
      match hints with
      | 1::hs => replay code fuel dst hs locals s (And path q)
      | 0::hs => replay code fuel (pc+1) hs locals s (And path (Not q))
      | _ => none
    | some (.dispatch table other), .num x::s =>
      match hints with
      | 0::hs => replay code fuel (pc+1) hs locals s path
      | 1::hs => replay code fuel other hs locals s
          (table.foldl (fun p row => And p (Not (x = row.1))) path)
      | (i+2)::hs =>
        match table[i]? with
        | some (key,dst) => replay code fuel dst hs locals s (And path (x = key))
        | none => none
      | [] => none
    | some .plus, .num y::.num x::s => next locals (.num (x + y)::s) path
    | some .rem, .num d::.num x::s =>
      if d = 0 then none
      else next locals (.num (if d < 0 then -((-x) % (-d)) else x % d)::s) path
    | some .quot, .num d::.num x::s =>
      if d = 0 then none
      else next locals (.num (if d < 0 then (-x) / (-d) else x / d)::s) path
    | some .mul, .num y::.num x::s => next locals (.num (x * y)::s) path
    | some .minus, .num y::.num x::s => next locals (.num (x - y)::s) path
    | some .plus, .bytes y::.bytes x::s => next locals (.bytes (x ++ y)::s) path
    | some (.cmp rel), .num y::.num x::s => next locals (.flag (rel x y)::s) path
    | some .successor, .num x::s => next locals (.num (x + 1)::s) path
    | some .predecessor, .num x::s => next locals (.num (x - 1)::s) path
    | some .negate, .num x::s => next locals (.num (-x)::s) path
    | some .positive, .num x::s => next locals (.num x::s) path
    | some .complement, .num x::s => next locals (.num (-x - 1)::s) path
    | some .magnitude, .num x::s => next locals (.num (Int.ofNat x.natAbs)::s) path
    | some .neg, .flag p::s => next locals (.flag (Not p)::s) path
    | some .member, .num x::.num y::s => next locals (.flag (y = x)::s) path
    | some .member, .num x::.interval a b ex::s =>
      next locals (.flag (inside x a b ex)::s) path
    | some .stringify, .num n::s => next locals (.bytes (toString n).toUTF8.data.toList::s) path
    | some .stringify, .bytes b::s => next locals (.bytes b::s) path
    | some .finishString, .bytes b::_::s => next locals (.bytes b::s) path
    | some (.concat n), s =>
      match collect n s [] with
      | some (rest,b) => next locals (.bytes b::rest) path
      | none => none
    | some .invoke, [.bytes b,.receiver] =>
      match hints, code[pc+1]? with
      | [], some .leave => some (path,b)
      | _, _ => none
    | _, _ => none

-- Use a positive divisor in Lean even for a negative Ruby coefficient.
theorem positiveCut (a b x t : Int) (ha : 0 < a) :
    a*x+b < t <-> x < -((b-t)/a) := by
  have h : -x <= (b-t)/a <-> -x*a <= b-t := Int.le_ediv_iff_mul_le ha
  rw [Int.neg_mul, Int.mul_comm x a] at h
  omega

theorem negativeCut (a b x t : Int) (ha : a < 0) :
    a*x+b < t <-> (b-t)/(-a)+1 <= x := by
  have h : (b-t)/(-a) < x <-> b-t < x*(-a) := Int.ediv_lt_iff_lt_mul (by omega)
  rw [Int.mul_neg, Int.mul_comm x a] at h
  omega

theorem positiveQuotientCut (x d t : Int) (hd : 0 < d) :
    x / d < t <-> x < t*d := Int.ediv_lt_iff_lt_mul hd

theorem negativeQuotientCut (x d t : Int) (hd : d < 0) :
    (-x) / (-d) < t <-> t*d+1 <= x := by
  rw [Int.ediv_lt_iff_lt_mul (by omega : 0 < -d), Int.mul_neg]
  omega

theorem positiveRemainder (x d : Int) (hd : 0 < d) :
    0 <= x % d /\ x % d < d /\ d * (x / d) + x % d = x := by
  exact And.intro (Int.emod_nonneg x (by omega))
    (And.intro (Int.emod_lt_of_pos x hd) (by rw [Int.add_comm]; exact Int.emod_add_mul_ediv x d))

theorem negativeRemainder (x d : Int) (hd : d < 0) :
    d < -((-x) % (-d)) /\ -((-x) % (-d)) <= 0 /\
    d * ((-x) / (-d)) + -((-x) % (-d)) = x := by
  have h := positiveRemainder (-x) (-d) (by omega)
  rw [Int.neg_mul] at h
  omega

-- The projection records integer cuts at 0 and 1 for the difference.
theorem differenceCuts (x y : Int) :
    (x < y <-> x-y < 0) /\ (x <= y <-> x-y < 1) /\
    (x > y <-> 1 <= x-y) /\ (x >= y <-> 0 <= x-y) /\
    (x = y <-> 0 <= x-y /\ x-y < 1) /\
    (Not (x = y) <-> x-y < 0 \/ 1 <= x-y) := by
  omega

inductive Arithmetic where
  | add | sub | mul

def Arithmetic.op : Arithmetic -> Op
  | .add => .plus
  | .sub => .minus
  | .mul => .mul

def Arithmetic.eval : Arithmetic -> Int -> Int -> Int
  | .add => Int.add
  | .sub => Int.sub
  | .mul => Int.mul

-- A derivation describes a fragment of the actual replay program.
inductive Calculates (code : List Op) (locals : List Value) :
    Nat -> Nat -> Int -> Prop where
  | literal {pc x} (ins : code[pc]? = some (.push (.num x))) :
      Calculates code locals pc 1 x
  | input {pc slot x} (ins : code[pc]? = some (.load slot))
      (bound : locals[slot]? = some (.num x)) : Calculates code locals pc 1 x
  | binary {pc a b x y} (op : Arithmetic)
      (left : Calculates code locals pc a x)
      (right : Calculates code locals (pc+a) b y)
      (ins : code[pc+a+b]? = some op.op) :
      Calculates code locals pc (a+b+1) (op.eval x y)

theorem Calculates.replay_correct {code locals pc size value}
    (derivation : Calculates code locals pc size value)
    (hints : List Nat) (stack : List Value) (path : Prop) (fuel : Nat) :
    replay code (size+fuel) pc hints locals stack path =
      replay code fuel (pc+size) hints locals (.num value::stack) path := by
  induction derivation generalizing stack fuel with
  | literal ins => rw [Nat.add_comm 1, replay.eq_def]; simp only [ins]
  | input ins bound => rw [Nat.add_comm 1, replay.eq_def]; simp only [ins, bound]
  | @binary pc a b x y op left right ins ihl ihr =>
    rw [show a+b+1+fuel = a+(b+(fuel+1)) by omega, ihl, ihr,
        show pc+(a+b+1) = pc+a+b+1 by omega, replay.eq_def]
    simp only [ins]
    cases op <;> rfl

end GuardVM
