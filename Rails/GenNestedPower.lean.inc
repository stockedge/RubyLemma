
namespace NestedAssign

inductive PowerOp where
  | read (index : Nat)
  | lit (value : Int)
  | add
  | sub
  | mul
  | pow

def powerValue (x : Int) : Nat -> Int
  | 0 => 1
  | 1 => x
  | n + 2 => powerValue x (n + 1) * x

theorem powerValue_eq_pow (x : Int) (n : Nat) : powerValue x n = x ^ n := by
  induction n with
  | zero => simp [powerValue]
  | succ n ih =>
      cases n with
      | zero => simp [powerValue, Int.pow_succ]
      | succ n => rw [powerValue, ih, Int.pow_succ x (n + 1)]

def powerRun (locals : List (Option Value)) : List PowerOp → List Int → Option Int
  | [], [value] => some value
  | [], _ => none
  | .read index :: ops, stack =>
      if index < locals.length then
        match locals[index]? with
        | some (some (.atom value)) => powerRun locals ops (value :: stack)
        | _ => none
      else
        none
  | .lit value :: ops, stack => powerRun locals ops (value :: stack)
  | .add :: ops, right :: left :: stack =>
      powerRun locals ops ((left + right) :: stack)
  | .sub :: ops, right :: left :: stack =>
      powerRun locals ops ((left - right) :: stack)
  | .mul :: ops, right :: left :: stack =>
      powerRun locals ops ((left * right) :: stack)
  | .pow :: ops, right :: left :: stack =>
      if right < 0 then
        none
      else
        powerRun locals ops ((powerValue left right.toNat) :: stack)
  | _, _ => none

def powerUpdates
    (updates : List (Nat × List PowerOp))
    (locals : List (Option Value)) : Option (List (Option Value)) :=
  updates.foldl
    (fun result update =>
      match result with
      | none => none
      | some currentLocals =>
          let (index, ops) := update
          if index < currentLocals.length then
            match powerRun currentLocals ops [] with
            | some value => some (currentLocals.set index (some (.atom value)))
            | none => none
          else
            none)
    (some locals)

end NestedAssign
