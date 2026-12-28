namespace EvalWritePath

inductive Op where
  | emit (op : EvalScope.Op)
  | branch (value polarity : Bool) (dest : Nat)
  | jump (dest : Nat)
  | finish

def select (code : List Op) : Nat → Nat → Option (List EvalScope.Op)
  | 0, _ => none
  | fuel+1, pc =>
    match code[pc]? with
    | some (.emit op) => (select code fuel (pc+1)).map (op :: ·)
    | some (.branch v b dest) => select code fuel (if v == b then dest else pc+1)
    | some (.jump dest) => select code fuel dest
    | some .finish => some [.push 0,.leave]
    | none => none

def run (code : List Op) (frame : EvalScope.Frame) : Option (Int × List EvalScope.Frame) :=
  (select code code.length 0).bind fun ops => EvalScope.run ops [frame] []

end EvalWritePath
