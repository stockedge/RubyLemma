import Std

namespace EvalTrim

def white (n : Nat) : Bool :=
  n == 0 || (9 ≤ n && n ≤ 13) || n == 32

def paragraph : List Nat → List Nat
  | 10 :: 13 :: xs => paragraph xs
  | 10 :: xs => paragraph xs
  | xs => xs

def applyTrim (op : Nat) (xs arg : List Nat) : List Nat :=
  match op with
  | 0 =>
      let left := xs.dropWhile white
      left.reverse.dropWhile white |>.reverse
  | 1 => xs.dropWhile white
  | 2 => xs.reverse.dropWhile white |>.reverse
  | 3 =>
      match xs.reverse with
      | 10 :: 13 :: rest => rest.reverse
      | _ :: rest => rest.reverse
      | [] => []
  | 4 =>
      match arg with
      | [10] =>
          match xs.reverse with
          | 10 :: 13 :: rest => rest.reverse
          | 10 :: rest => rest.reverse
          | 13 :: rest => rest.reverse
          | _ => xs
      | [] => (paragraph xs.reverse).reverse
      | _ =>
          if arg.reverse.isPrefixOf xs.reverse then
            (xs.reverse.drop arg.length).reverse
          else xs
  | 5 => if arg.isPrefixOf xs then xs.drop arg.length else xs
  | 6 =>
      if arg.reverse.isPrefixOf xs.reverse then
        (xs.reverse.drop arg.length).reverse
      else xs
  | _ => xs

end EvalTrim
