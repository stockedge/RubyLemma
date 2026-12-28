namespace TrimVM

inductive V where
  | num (n : Int)
  | flag (b : Bool)
  | text (xs : List Nat)
  | receiver
  | unset
deriving Repr, DecidableEq

inductive Op where
  | push (v : V)
  | load (k : Nat)
  | store (k : Nat)
  | cmp (rel : Int → Int → Bool)
  | arithmetic (f : Int → Int → Int)
  | branch (pos : Bool) (skip : Nat)
  | jump (skip : Nat)
  | trim0 (op : Nat)
  | trim1 (op : Nat)
  | invoke
  | leave

def run : Nat → List Op → List V → List V → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, code, locals, stack =>
      match code with
      | [] => none
      | .push v :: rest =>
          run fuel rest locals (v :: stack)
      | .load k :: rest =>
          match locals[k]? with
          | some v => run fuel rest locals (v :: stack)
          | none => none
      | .store k :: rest =>
          match stack with
          | v :: tail => run fuel rest (locals.set k v) tail
          | [] => none
      | .cmp rel :: rest =>
          match stack with
          | .num right :: .num left :: tail =>
              run fuel rest locals (.flag (rel left right) :: tail)
          | _ => none
      | .arithmetic f :: rest =>
          match stack with
          | .num right :: .num left :: tail =>
              run fuel rest locals (.num (f left right) :: tail)
          | _ => none
      | .branch pos skip :: rest =>
          match stack with
          | .flag b :: tail =>
              if b == pos then
                run fuel (rest.drop skip) locals tail
              else
                run fuel rest locals tail
          | _ => none
      | .jump skip :: rest =>
          run fuel (rest.drop skip) locals stack
      | .trim0 op :: rest =>
          match stack with
          | .text xs :: tail =>
              let arg := if op == 4 then [10] else []
              run fuel rest locals (.text (EvalTrim.applyTrim op xs arg) :: tail)
          | _ => none
      | .trim1 op :: rest =>
          match stack with
          | .text arg :: .text xs :: tail =>
              run fuel rest locals (.text (EvalTrim.applyTrim op xs arg) :: tail)
          | _ => none
      | [.invoke, .leave] =>
          match stack with
          | [.text xs, .receiver] => some xs
          | _ => none
      | _ => none

end TrimVM
