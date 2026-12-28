def inInt64 (v : Int) : Bool :=
  decide (-9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807)

def checkedOperands (db : List Int) : List Op → Option (List Int)
  | [] => some []
  | .dbAdd k n :: rest =>
      match db[k]? with
      | none => none
      | some v =>
          (checkedOperands (db.set k (v + n)) rest).map
            (fun xs => n :: (v + n) :: xs)
  | .startTx :: rest => checkedOperands db rest
  | .commit :: rest => checkedOperands db rest
  | .savepoint :: rest => checkedOperands db rest
  | .release :: rest => checkedOperands db rest
  | _ :: _ => none

def safeProgram (db : List Int) (ops : List Op) : Bool :=
  match checkedOperands db ops with
  | none => false
  | some values => (db ++ values).all inInt64
