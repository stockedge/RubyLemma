namespace EvalGuard

inductive Guard where
  | atom (offset : Nat) (value : Bool)
  | neg (a : Guard)
  | both (a b : Guard)
  | either (a b : Guard)

def value : Guard → Bool
  | .atom _ v => v
  | .neg a => !(value a)
  | .both a b => value a && value b
  | .either a b => value a || value b

def run : Guard → Bool × List Nat
  | .atom i v => (v,[i])
  | .neg a => (!(run a).1,(run a).2)
  | .both a b =>
    if (run a).1 then ((run b).1,(run a).2 ++ (run b).2) else (false,(run a).2)
  | .either a b =>
    if (run a).1 then (true,(run a).2) else ((run b).1,(run a).2 ++ (run b).2)

theorem sound (g : Guard) : (run g).1 = value g := by
  induction g with
  | atom => rfl
  | neg a ih => simp [run,value,ih]
  | both a b ha hb | either a b ha hb =>
    cases h : (run a).1 <;> simp [run,value,h,← ha,hb]

theorem skipRightAnd (a b : Guard) (h : (run a).1 = false) :
    run (.both a b) = (false,(run a).2) := by simp [run,h]

theorem skipRightOr (a b : Guard) (h : (run a).1 = true) :
    run (.either a b) = (true,(run a).2) := by simp [run,h]

end EvalGuard
