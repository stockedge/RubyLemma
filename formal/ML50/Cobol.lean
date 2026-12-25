import ML50.ExtendedIR

namespace ML50.ExtendedIR.Cobol

structure Plan where
  inputDigits : Nat
  totalDigits : Nat
  scale : Nat
  rate : Nat
  initial : Nat
  packed : Bool
  deriving DecidableEq

def checked : Plan := ⟨6, 5, 2, 105, 777, true⟩

structure Cell where
  cents : Int
  overflow : Bool
  deriving DecidableEq, Repr

def quantize (p : Plan) (rounding : Bool) (n : Nat) : Nat :=
  (n * p.rate + if rounding then 50 else 0) / 100

def storeTotal (p : Plan) (rounding : Bool) (amount : Int) : Cell :=
  let q := quantize p rounding amount.natAbs
  if q < 10 ^ p.totalDigits then
    ⟨if amount < 0 then -(q : Int) else q, false⟩
  else ⟨p.initial, true⟩

def invoice (p : Plan) (amount : Int) : Option (Cell × Cell) :=
  if p.packed && p.scale == 2 && amount.natAbs < 10 ^ p.inputDigits then
    some (storeTotal p false amount, storeTotal p true amount)
  else none

-- Separate decimal digit semantics: discard fractional cents, then
-- increment the magnitude if the first discarded digit is at least five.
def decimalRule (n : Nat) (rounding : Bool) : Nat :=
  let whole := n + n / 20
  if rounding && n % 20 ≥ 10 then whole + 1 else whole

theorem decimal_preserved (n : Nat) (r : Bool) :
    quantize checked r n = decimalRule n r := by
  cases r <;> simp [quantize, checked, decimalRule] <;> first | omega | split <;> omega

theorem truncation_bounds (n : Nat) :
    let q := quantize checked false n
    100 * q ≤ n * 105 ∧ n * 105 < 100 * (q + 1) := by
  simp [quantize, checked]
  omega

theorem nearest_bounds (n : Nat) :
    let q := quantize checked true n
    100 * q ≤ n * 105 + 50 ∧ n * 105 < 100 * q + 50 := by
  simp [quantize, checked]
  omega

theorem tie_away (n : Nat) (h : n % 20 = 10) :
    quantize checked true n = quantize checked false n + 1 := by
  simp [decimal_preserved, decimalRule, h]

theorem size_threshold (a : Int) (r : Bool) :
    (storeTotal checked r a).overflow = true ↔
      a.natAbs ≥ (if r then 95238 else 95239) := by
  by_cases h : quantize checked r a.natAbs < 10 ^ checked.totalDigits <;>
    simp [storeTotal, h] <;> cases r <;> simp [quantize, checked] at * <;> omega

theorem unchanged_on_error (a : Int) (r : Bool)
    (h : (storeTotal checked r a).overflow = true) :
    (storeTotal checked r a).cents = 777 := by
  by_cases k : quantize checked r a.natAbs < 10 ^ checked.totalDigits <;>
    simp [storeTotal, k] at *
  rfl

theorem input_guard (a : Int) : invoice checked a = none ↔ 999999 < a.natAbs := by
  by_cases k : a.natAbs < 1000000 <;> simp [invoice, checked, k] <;> omega

theorem signed_success (a : Int) (r : Bool)
    (h : (storeTotal checked r a).overflow = false) :
    (storeTotal checked r a).cents =
      (if a < 0 then -1 else 1) * (decimalRule a.natAbs r : Int) := by
  by_cases k : quantize checked r a.natAbs < 10 ^ checked.totalDigits <;>
    simp [storeTotal, k] at *
  rw [decimal_preserved]
  split <;> simp

def emit (p : Plan) (_ : p = checked) : String :=
  "identification division.\n" ++
  "program-id. regenerated.\n" ++
  "data division.\n" ++
  "working-storage section.\n" ++
  "01 raw-amount pic x(7).\n" ++
  "01 amount-cents pic s9(" ++ toString p.inputDigits ++ ") comp-3.\n" ++
  "01 truncated-total pic s9(3)v99 comp-3.\n" ++
  "01 rounded-total pic s9(3)v99 comp-3.\n" ++
  "01 truncated-error pic 9.\n" ++
  "01 rounded-error pic 9.\n" ++
  "01 shown-t pic +999.99.\n" ++
  "01 shown-r pic +999.99.\n" ++
  "procedure division.\n" ++
  "    perform with test after until raw-amount = spaces\n" ++
  "        accept raw-amount\n" ++
  "        if raw-amount = spaces stop run end-if\n" ++
  "        move function numval(raw-amount) to amount-cents\n" ++
  "        move zero to truncated-error rounded-error\n" ++
  "        move " ++ toString (p.initial / 100) ++ "." ++ toString (p.initial % 100) ++ " to truncated-total rounded-total\n" ++
  "        compute truncated-total = amount-cents * 1." ++ ((toString (100 + p.rate % 100)).drop 1).toString ++ " / 100\n" ++
  "            on size error move 1 to truncated-error\n" ++
  "        end-compute\n" ++
  "        compute rounded-total rounded = amount-cents * 1." ++ ((toString (100 + p.rate % 100)).drop 1).toString ++ " / 100\n" ++
  "            on size error move 1 to rounded-error\n" ++
  "        end-compute\n" ++
  "        move truncated-total to shown-t\n" ++
  "        move rounded-total to shown-r\n" ++
  "        display shown-t \" \" truncated-error \" \" shown-r \" \" rounded-error\n" ++
  "    end-perform.\n"

end ML50.ExtendedIR.Cobol
