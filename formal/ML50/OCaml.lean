import ML50.ExtendedIR

namespace ML50.ExtendedIR.OCaml

inductive Request where
  | anonymous
  | member (n : Int)
  | admin (n : Int)
  deriving DecidableEq, Repr

structure Plan where
  fee : Int
  cap : Int
  deriving DecidableEq

def checked : Plan := ⟨5,500⟩

def wrap (x : Int) : Int :=
  (x + 4611686018427387904) % 9223372036854775808 - 4611686018427387904

abbrev Action := Except Int Int × Nat

def charge (p : Plan) (n : Int) (trace : Nat) : Action :=
  (if n < 0 then .error 7 else .ok (wrap (n + p.fee)), trace * 10 + 2)

def eval (p : Plan) (req : Request) : Action :=
  match req with
  | .anonymous => (.error 3, 1)
  | .member n =>
    match charge p n 1 with
    | (.error c,t) => (.error c,t)
    | (.ok v,t) => (if v < 0 ∨ v > p.cap then .error 9 else .ok v, t * 10 + 3)
  | .admin n =>
    match charge p n 1 with
    | (.error c,t) => (.error c,t)
    | (.ok v,t) => (.ok v, t * 10 + 4)

def finish (a : Action) : Int × Int × Nat :=
  match a with
  | (.error c,t) => (c,0,t * 10 + 5)
  | (.ok v,t) => (0,v,t)

def observe (p : Plan) (req : Request) := finish (eval p req)

theorem machine_range (x : Int) :
    -4611686018427387904 ≤ wrap x ∧ wrap x ≤ 4611686018427387903 := by
  unfold wrap
  omega

theorem charge_wrap (n : Int) (lo : 0 ≤ n) (hi : n ≤ 4611686018427387903) :
    wrap (n+5) = if n > 4611686018427387898 then n-9223372036854775803 else n+5 := by
  unfold wrap
  split <;> omega

theorem anonymous_trace (p : Plan) : observe p .anonymous = (3,0,15) := rfl

theorem negative_stops (p : Plan) (n : Int) (h : n < 0) :
    observe p (.member n) = (7,0,125) ∧ observe p (.admin n) = (7,0,125) := by
  simp [observe, eval, charge, h, finish]

theorem admin_trace (p : Plan) (n : Int) (h : 0 ≤ n) :
    observe p (.admin n) = (0,wrap (n+p.fee),124) := by
  simp [observe, eval, charge, show ¬ n < 0 by omega, finish]

theorem member_trace (n : Int) (lo : 0 ≤ n) (hi : n ≤ 4611686018427387903) :
    observe checked (.member n) = if n ≤ 495 then (0,n+5,123) else (9,0,1235) := by
  simp [observe, eval, charge, checked, show ¬ n < 0 by omega, charge_wrap n lo hi]
  by_cases big : n > 4611686018427387898
  · simp [big, show n-9223372036854775803 < 0 by omega, show ¬ n ≤ 495 by omega, finish]
  · by_cases small : n ≤ 495
    · simp [big, small, show ¬ n+5 < 0 by omega, show ¬ 500 < n+5 by omega, finish]
    · simp [big, small, show 500 < n+5 by omega, finish]

theorem cap_reorder (x cap : Int) : (x < 0 ∨ x > cap) ↔ (x > cap ∨ x < 0) := or_comm

def emit (p : Plan) (_ : p = checked) : String :=
  "type request = Anonymous | Member of int | Admin of int\n" ++
  "exception Denied of int\n" ++
  "\n" ++
  "let decide req =\n" ++
  "  let trace = ref 0 in\n" ++
  "  let mark n = trace := !trace * 10 + n in\n" ++
  "  let charge n =\n" ++
  "    mark 2;\n" ++
  "    if n < 0 then raise (Denied 7);\n" ++
  "    n + " ++ toString p.fee ++ "\n" ++
  "  in\n" ++
  "  let result =\n" ++
  "    try\n" ++
  "      mark 1;\n" ++
  "      match req with\n" ++
  "      | Anonymous -> raise (Denied 3)\n" ++
  "      | Member n ->\n" ++
  "          let fee = charge n in\n" ++
  "          mark 3;\n" ++
  "          if fee > " ++ toString p.cap ++ " || fee < 0 then raise (Denied 9);\n" ++
  "          (0, fee)\n" ++
  "      | Admin n ->\n" ++
  "          let fee = charge n in\n" ++
  "          mark 4;\n" ++
  "          (0, fee)\n" ++
  "    with Denied code ->\n" ++
  "      mark 5;\n" ++
  "      (code, 0)\n" ++
  "  in\n" ++
  "  let code, fee = result in\n" ++
  "  (code, fee, !trace)\n"

end ML50.ExtendedIR.OCaml
