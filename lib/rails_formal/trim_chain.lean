namespace EvalTrim

def replay (input : List Nat) :
    List (Nat × List Nat × List Nat × List Nat) → Option (List Nat)
  | [] => some input
  | (op, arg, before, after) :: rest =>
      if input == before && applyTrim op input arg == after then
        replay after rest
      else none

end EvalTrim
