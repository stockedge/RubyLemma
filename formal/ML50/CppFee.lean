import ML50.ExtendedIR

namespace ML50.ExtendedIR.CppFee

structure Plan where
  radix : Nat
  threshold : Nat
  high : Nat
  low : Nat
  business : Nat
  outer : Nat
  inner : Nat
  empty : Nat
  code : Nat
  deriving DecidableEq

def checked : Plan := ⟨10, 500, 3, 5, 7, 1, 2, 0, 9⟩

inductive Exit where
  | returned (value : Int)
  | raised (code : Nat)
  deriving DecidableEq

structure Frame where
  exit : Exit
  trace : Nat := 0
  caught : Nat := 0
  deriving DecidableEq

def leave (p : Plan) (tag : Nat) (f : Frame) : Frame :=
  { f with trace := f.trace * p.radix + tag }

def handle (f : Frame) : Frame :=
  match f.exit with
  | .raised code => { f with exit := .returned (-(code : Int)), caught := f.trace }
  | .returned _ => f

def run (p : Plan) (q u : Nat) (business : Bool) : Frame :=
  let base := q * u
  let charge := if business then p.business else if base ≥ p.threshold then p.high else p.low
  let body : Frame := { exit := if q = p.empty then .raised p.code else .returned (base + charge : Nat) }
  leave p p.outer (handle (leave p p.inner body))

theorem unwind (f : Frame) :
    (leave checked 1 (handle (leave checked 2 f))).trace = f.trace * 100 + 21 := by
  cases f with
  | mk exit trace caught => cases exit <;> simp [leave, handle, checked] <;> omega

theorem empty_order (u : Nat) (b : Bool) :
    run checked 0 u b = ⟨.returned (-9), 21, 2⟩ := by rfl

theorem fee_correct (q u : Nat) (b : Bool) (nonempty : q ≠ 0) :
    run checked q u b =
      ⟨.returned ((q * u : Nat) + (if b then 7 else if q * u < 500 then 5 else 3) : Int), 21, 0⟩ := by
  cases b <;> by_cases h : q * u < 500 <;>
    simp [run, checked, leave, handle, nonempty, h, show (q * u ≥ 500) ↔ ¬ q * u < 500 by omega]

theorem promoted_safe (q u : Nat) (hq : q ≤ 255) (hu : u ≤ 255) :
    q * u + 7 ≤ 2147483647 := by
  have := Nat.mul_le_mul hq hu
  omega

def emit (p : Plan) (_ : p = checked) : String :=
  "struct Order { unsigned char qty; unsigned char unit; bool business; };\n" ++
  "struct Guard { int& trace; int tag; ~Guard() { trace = trace * " ++ toString p.radix ++ " + tag; } };\n" ++
  "int price(int x) { return x + (x >= " ++ toString p.threshold ++ " ? " ++ toString p.high ++ " : " ++ toString p.low ++ "); }\n" ++
  "int price(unsigned x) { return static_cast<int>(x) + " ++ toString p.business ++ "; }\n" ++
  "int fee(Order order, int& trace, int& caught) {\n" ++
  "  Guard outer{trace, " ++ toString p.outer ++ "};\n" ++
  "  try { Guard inner{trace, " ++ toString p.inner ++ "};\n" ++
  s!"    if (order.qty == {p.empty}) throw {p.code};\n" ++
  "    int base = order.qty * order.unit;\n" ++
  "    return order.business ? price(static_cast<unsigned>(base)) : price(base);\n" ++
  "  } catch (int code) { caught = trace; return -code; }\n}\n" ++
  "struct Result { int value, trace, caught; };\n" ++
  "Result guarded(long long q, long long u, long long b) {\n" ++
  "  if (q < 0 || q > 255 || u < 0 || u > 255 || b < 0 || b > 1) return {-10, 0, 0};\n" ++
  "  int t = 0, c = 0;\n" ++
  "  int v = fee({static_cast<unsigned char>(q), static_cast<unsigned char>(u), b != 0}, t, c);\n" ++
  "  return {v, t, c};\n}\n"

end ML50.ExtendedIR.CppFee
