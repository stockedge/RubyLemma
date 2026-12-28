namespace TrimVM

def branchLocals : Nat → List Op → List V → List V → Option (List V)
  | 0, _, _, _ => none
  | fuel + 1, code, locals, stack =>
      match code, stack with
      | .push .receiver :: rest, [] =>
          if rest.all noStore then some locals else none
      | .push (.num n) :: rest, _ =>
          branchLocals fuel rest locals (.num n :: stack)
      | .load k :: rest, _ =>
          match locals[k]? with
          | some (.num n) => branchLocals fuel rest locals (.num n :: stack)
          | some (.flag b) => branchLocals fuel rest locals (.flag b :: stack)
          | _ => none
      | .store k :: rest, .num n :: tail =>
          if k < locals.length then
            branchLocals fuel rest (locals.set k (.num n)) tail
          else none
      | .arithmetic f :: rest, .num right :: .num left :: tail =>
          branchLocals fuel rest locals (.num (f left right) :: tail)
      | .cmp rel :: rest, .num right :: .num left :: tail =>
          branchLocals fuel rest locals (.flag (rel left right) :: tail)
      | .branch pos skip :: rest, .flag b :: tail =>
          branchLocals fuel (if b == pos then rest.drop skip else rest) locals tail
      | .jump skip :: rest, _ =>
          branchLocals fuel (rest.drop skip) locals stack
      | _, _ => none

end TrimVM
