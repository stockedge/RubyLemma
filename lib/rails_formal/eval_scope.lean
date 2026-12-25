import Std

namespace EvalScope

abbrev Frame := List (Option Int)

inductive Op where
  | push (n : Int)
  | get (depth : Nat) (index : Nat)
  | put (depth : Nat) (index : Nat)
  | add | sub | mul | dup | pop | leave

-- CRuby local indices count backwards from the end of each local table.
def slot (f : Frame) (n : Nat) : Option Nat :=
  if 3 <= n && n <= f.length + 2 then some (f.length + 2 - n) else none

def run : List Op -> List Frame -> List Int -> Option (Prod Int (List Frame))
  | [.leave], frames, [v] => some (v,frames)
  | .push n :: code, fs, s => run code fs (n :: s)
  | .get depth n :: code, fs, s => do
    let frame <- fs[depth]?
    let i <- slot frame n
    let some (some v) := frame[i]? | none
    run code fs (v :: s)
  | .put depth n :: code, fs, v :: s => do
    let frame <- fs[depth]?
    let i <- slot frame n
    run code (fs.set depth (frame.set i (some v))) s
  | .add :: code, fs, y :: x :: s => run code fs ((x+y) :: s)
  | .sub :: code, fs, y :: x :: s => run code fs ((x-y) :: s)
  | .mul :: code, fs, y :: x :: s => run code fs ((x*y) :: s)
  | .dup :: code, fs, x :: s => run code fs (x :: x :: s)
  | .pop :: code, fs, _ :: s => run code fs s
  | _, _, _ => none

def chain : List (Prod Nat (List Op)) -> List Frame -> Option (Prod (List Int) (List Frame))
  | [], fs => some ([], fs)
  | (n, code) :: rest, fs => do
    let (v, _ :: next) <- run code (List.replicate n none :: fs) [] | none
    let (vs, final) <- chain rest next
    pure (v :: vs, final)

-- Independent chunks compose only at the very same intermediate state.
theorem chain_append (xs ys : List (Prod Nat (List Op)))
    (start mid final : List Frame) (a b : List Int)
    (first : chain xs start = some (a, mid))
    (second : chain ys mid = some (b, final)) :
    chain (xs ++ ys) start = some (a ++ b, final) := by
  induction xs generalizing start a with
  | nil =>
    simp [chain] at first
    obtain rfl := first.1
    simpa [first.2] using second
  | cons head rest ih =>
    obtain ⟨n, code⟩ := head
    cases h : run code (List.replicate n none :: start) [] with
    | none => simp [chain, h] at first
    | some pair =>
      obtain ⟨v, frames⟩ := pair
      cases frames with
      | nil => simp [chain, h] at first
      | cons inner next =>
        cases tailEq : chain rest next with
        | none => simp [chain, h, tailEq] at first
        | some tail =>
          obtain ⟨vs, last⟩ := tail
          simp [chain, h, tailEq] at first
          obtain ⟨rfl, rfl⟩ := first
          simp [chain, h, ih next vs tailEq]

end EvalScope
