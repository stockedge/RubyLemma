namespace NestedAssign

inductive TestOp where
  | read : Nat → TestOp
  | flag : Bool → TestOp
  | lit : Int → TestOp
  | add : TestOp
  | sub : TestOp
  | mul : TestOp
  | lt : TestOp
  | le : TestOp
  | gt : TestOp
  | ge : TestOp
  | eq : TestOp

def testRun (locals : List (Option Value)) : List TestOp → List Int → Option Bool
  | [], _ => none
  | [.flag value], [] => some value
  | [.lt], [right, left] => some (left < right)
  | [.le], [right, left] => some (left ≤ right)
  | [.gt], [right, left] => some (right < left)
  | [.ge], [right, left] => some (right ≤ left)
  | [.eq], [right, left] => some (left = right)
  | .read index :: ops, stack =>
      if index < locals.length then
        match locals[index]? with
        | some (some (.atom value)) => testRun locals ops (value :: stack)
        | _ => none
      else
        none
  | .lit value :: ops, stack => testRun locals ops (value :: stack)
  | .add :: ops, right :: left :: stack => testRun locals ops ((left + right) :: stack)
  | .sub :: ops, right :: left :: stack => testRun locals ops ((left - right) :: stack)
  | .mul :: ops, right :: left :: stack => testRun locals ops ((left * right) :: stack)
  | _, _ => none

def matcher (locals : List (Option Value)) (prefixOps : List Op) (tailOps : List TestOp) : Option Bool :=
  match run (prefixOps ++ [.pack 0, .leave]) locals [] with
  | some (updatedLocals, _) => testRun updatedLocals tailOps []
  | none => none

end NestedAssign
