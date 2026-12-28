namespace TrimVM

def noStore : Op → Bool
  | .store _ => false
  | _ => true

def prefixLocals : List Op → List V → List V → Option (List V)
  | .push .receiver :: rest, locals, [] =>
      if rest.all noStore then some locals else none
  | .push (.num n) :: rest, locals, stack =>
      prefixLocals rest locals (.num n :: stack)
  | .load k :: rest, locals, stack =>
      match locals[k]? with
      | some (.num n) => prefixLocals rest locals (.num n :: stack)
      | _ => none
  | .store k :: rest, locals, .num n :: stack =>
      if k < locals.length then
        prefixLocals rest (locals.set k (.num n)) stack
      else none
  | .arithmetic f :: rest, locals, stack =>
      match stack with
      | .num right :: .num left :: tail =>
          prefixLocals rest locals (.num (f left right) :: tail)
      | _ => none
  | _, _, _ => none

def prefixValue (state : Option (List V)) (slot : Nat) : Option Int := do
  let locals <- state
  match locals[slot]? with
  | some (.num value) => some value
  | _ => none

end TrimVM
