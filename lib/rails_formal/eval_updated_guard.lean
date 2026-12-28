namespace EvalUpdated

inductive Op where
  | emit (op : EvalScope.Op)
  | test (offset : Nat) (loads : List EvalOperand.Op)
  | dup | pop | neg
  | branch (polarity : Bool) (dest : Nat)
  | jump (dest : Nat)
  | finish

abbrev State := Option (Int × List EvalScope.Frame)

def flush (pending : List EvalScope.Op) (frame : EvalScope.Frame) : State :=
  EvalScope.run (pending.reverse ++ [.push 0,.leave]) [frame] []

def run {α : Type} (done : List Nat → State → Option α) (code : List Op) (pack : EvalScope.Frame → EvalOperand.Frames) :
    Nat → Nat → EvalScope.Frame → List EvalScope.Op → List Bool → List Nat → Option α
  | 0, _, _, _, _, _ => none
  | fuel+1, pc, frame, pending, stack, visited =>
    match code[pc]?, stack with
    | some (.emit op), [] => run done code pack fuel (pc+1) frame (op :: pending) [] visited
    | some (.jump dest), _ => run done code pack fuel dest frame pending stack visited
    | some (.test offset loads), [] => do
      let (_, [current]) ← flush pending frame | none
      let b ← EvalOperand.run (pack current) loads []
      if b then run done code pack fuel (pc+1) current [] [true] (offset :: visited)
      else run done code pack fuel (pc+1) current [] [false] (offset :: visited)
    | some .dup, b :: rest => run done code pack fuel (pc+1) frame pending (b :: b :: rest) visited
    | some .pop, _ :: rest => run done code pack fuel (pc+1) frame pending rest visited
    | some .neg, b :: rest => run done code pack fuel (pc+1) frame pending ((!b) :: rest) visited
    | some (.branch polarity dest), b :: rest =>
      run done code pack fuel (if b == polarity then dest else pc+1) frame pending rest visited
    | some .finish, [] => done visited.reverse (flush pending frame)
    | _, _ => none

theorem join {α β : Type} {f : α → β} {b : Bool} {x y : α} {u v : β}
    (yes : f x = u) (no : f y = v) :
    f (if b then x else y) = (if b then u else v) := by
  cases b
  · exact no
  · exact yes

def choose {α : Type} (test : Option Bool) (yes no : Option α) : Option α :=
  test.bind fun b => if b then yes else no

theorem choose_eq {α : Type} {test : Option Bool} {b : Bool} {x y u v : Option α}
    (ok : test = some b) (yes : b = true → x = u) (no : b = false → y = v) :
    choose test x y = (if b then u else v) := by
  subst test
  cases b
  · exact no rfl
  · exact yes rfl

end EvalUpdated
