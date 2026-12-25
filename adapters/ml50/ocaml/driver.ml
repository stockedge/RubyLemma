let parse = function
  | ["A"] -> Policy.Anonymous
  | ["M"; n] -> Policy.Member (int_of_string n)
  | ["D"; n] -> Policy.Admin (int_of_string n)
  | _ -> invalid_arg "request"

let () =
  if Sys.int_size <> 63 then failwith "requires 63-bit int";
  try
    while true do
      let req = read_line () |> String.split_on_char ' ' |> parse in
      let code, fee, trace = Policy.decide req in
      Printf.printf "%d %d %d\n" code fee trace
    done
  with End_of_file -> ()
