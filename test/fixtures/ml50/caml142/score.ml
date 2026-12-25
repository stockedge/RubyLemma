type tree = Leaf of int | Invalid of int | Fork of tree * tree;;
exception Bad of int;;

let rec score t =
  match t with
    Leaf n -> print_string "L"; n
  | Invalid e -> print_string "E"; raise (Bad e)
  | Fork (a,b) ->
      print_string "F";
      let x = score a in
      let y = score b in
      x + y;;

let classify n =
  if n < 0 then "negative"
  else if n = 0 then "zero" else "positive";;

let check t =
  (try
     let n = score t in
     print_string " "; print_string (classify n); print_string " "; print_int n
   with Bad e -> print_string " error "; print_int e);
  print_newline ();;
