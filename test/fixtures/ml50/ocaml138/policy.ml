type request = Anonymous | Member of int | Admin of int
exception Denied of int

let decide req =
  let trace = ref 0 in
  let mark n = trace := !trace * 10 + n in
  let charge n =
    mark 2;
    if n < 0 then raise (Denied 7);
    n + 5
  in
  let result =
    try
      mark 1;
      match req with
      | Anonymous -> raise (Denied 3)
      | Member n ->
          let fee = charge n in
          mark 3;
          if fee < 0 || fee > 500 then raise (Denied 9);
          (0, fee)
      | Admin n ->
          let fee = charge n in
          mark 4;
          (0, fee)
    with Denied code ->
      mark 5;
      (code, 0)
  in
  let code, fee = result in
  (code, fee, !trace)
