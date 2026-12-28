
namespace NestedAssign

def intRun (locals : List (Option Value)) : List TestOp → List Int → Option Int
  | [], [value] => some value
  | [], _ => none
  | .read index :: ops, stack =>
      if index < locals.length then
        match locals[index]? with
        | some (some (.atom value)) => intRun locals ops (value :: stack)
        | _ => none
      else
        none
  | .lit value :: ops, stack => intRun locals ops (value :: stack)
  | .add :: ops, right :: left :: stack =>
      intRun locals ops ((left + right) :: stack)
  | .sub :: ops, right :: left :: stack =>
      intRun locals ops ((left - right) :: stack)
  | .mul :: ops, right :: left :: stack =>
      intRun locals ops ((left * right) :: stack)
  | _, _ => none

def updateInts
    (updates : List (Nat × List TestOp))
    (locals : List (Option Value)) : Option (List (Option Value)) :=
  updates.foldl
    (fun result update =>
      match result with
      | none => none
      | some currentLocals =>
          let (index, ops) := update
          if index < currentLocals.length then
            match intRun currentLocals ops [] with
            | some value => some (currentLocals.set index (some (.atom value)))
            | none => none
          else
            none)
    (some locals)

def integerState (locals : List (Option Value)) (prefixOps : List Op)
    (updates : List (Nat × List TestOp)) : Option (List (Option Value)) :=
  match run (prefixOps ++ [.pack 0, .leave]) locals [] with
  | some (updatedLocals, _) => updateInts updates updatedLocals
  | none => none

def matcherInts
    (locals : List (Option Value))
    (prefixOps : List Op)
    (updates : List (Nat × List TestOp))
    (tailOps : List TestOp) : Option Bool :=
  match integerState locals prefixOps updates with
  | some finalLocals => testRun finalLocals tailOps []
  | none => none

end NestedAssign
