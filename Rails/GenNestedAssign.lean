import Std

namespace NestedAssign

inductive Value where
  | atom : Int → Value
  | arr : List Value → Value

inductive Op where
  | read : Nat → Op
  | write : Nat → Op
  | pack : Nat → Op
  | expand : Nat → Op
  | rev : Nat → Op
  | leave : Op

def run : List Op → List (Option Value) → List Value → Option (Prod (List (Option Value)) Value)
  | [], _, _ => none
  | [.leave], locals, [value] => some (locals, value)
  | .leave :: _, _, _ => none
  | .read index :: ops, locals, stack =>
      if index < locals.length then
        match locals[index]? with
        | some (some value) => run ops locals (value :: stack)
        | _ => none
      else
        none
  | .write index :: ops, locals, value :: stack =>
      if index < locals.length then
        run ops (locals.set index (some value)) stack
      else
        none
  | .write _ :: _, _, [] => none
  | .pack count :: ops, locals, stack =>
      if count ≤ stack.length then
        let values := (stack.take count).reverse
        run ops locals (Value.arr values :: stack.drop count)
      else
        none
  | .expand count :: ops, locals, Value.arr values :: stack =>
      if values.length = count then
        run ops locals (values ++ stack)
      else
        none
  | .expand _ :: _, _, _ => none
  | .rev count :: ops, locals, stack =>
      if count ≤ stack.length then
        run ops locals ((stack.take count).reverse ++ stack.drop count)
      else
        none

end NestedAssign
