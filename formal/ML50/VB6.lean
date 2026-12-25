import ML50.ExtendedIR

namespace ML50.ExtendedIR.VB6

inductive Value where
  | empty
  | null
  | long (n : Int)
  | nonnumeric
  deriving DecidableEq, Repr

structure Outcome where
  code : Int
  total : Int
  attempts : Int
  deriving DecidableEq, Repr

def units (value : Value) : Except Int Int :=
  match value with
  | .empty => .ok 0
  | .null => .error 94
  | .nonnumeric => .error 13
  | .long n => if -32768 ≤ n ∧ n ≤ 32767 then .ok n else .error 6

def charge (value : Value) (total attempts : Int) : Outcome :=
  if attempts = 2147483647 then ⟨6, total, attempts⟩
  else
    let next := attempts + 1
    match units value with
    | .error code => ⟨code, total, next⟩
    | .ok n =>
      if n < 0 then ⟨5, total, next⟩
      else if n + 25 > 32767 then ⟨6, total, next⟩
      else ⟨0, n + 25, next⟩

theorem counter_first (v : Value) (t : Int) :
    charge v t 2147483647 = ⟨6,t,2147483647⟩ := by simp [charge]

theorem null_empty (t a : Int) (h : a < 2147483647) :
    charge .null t a = ⟨94,t,a+1⟩ ∧ charge .empty t a = ⟨0,25,a+1⟩ := by
  simp [charge, units, show a ≠ 2147483647 by omega]

theorem type_mismatch (t a : Int) (h : a < 2147483647) :
    charge .nonnumeric t a = ⟨13,t,a+1⟩ := by simp [charge, units, show a ≠ 2147483647 by omega]

theorem integer_boundaries (n t a : Int) (h : a < 2147483647) :
    charge (.long n) t a =
      if n < -32768 ∨ 32742 < n then ⟨6,t,a+1⟩
      else if n < 0 then ⟨5,t,a+1⟩ else ⟨0,n+25,a+1⟩ := by
  by_cases bound : -32768 ≤ n ∧ n ≤ 32767 <;>
    simp [charge, units, show a ≠ 2147483647 by omega, bound] <;>
    repeat first | split | rfl | omega

theorem failed_write (v : Value) (t a : Int) (h : a ≤ 2147483647)
    (bad : (charge v t a).code ≠ 0) : (charge v t a).total = t := by
  by_cases e : a = 2147483647
  · simp [e, counter_first]
  have lt : a < 2147483647 := by omega
  cases v with
  | long n =>
    rw [integer_boundaries n t a lt] at bad ⊢
    split <;> simp_all
    split <;> simp_all
  | _ => simp_all [charge, units]

def fitsLong (n : Int) : Bool := decide (-2147483648 ≤ n ∧ n ≤ 2147483647)

def run (v : Value) (t a : Int) : Option Outcome :=
  let rawOk := match v with
    | .long n => fitsLong n
    | _ => true
  if rawOk && fitsLong a && -32768 ≤ t && t ≤ 32767 then some (charge v t a) else none

theorem wire_guard (n t a : Int) :
    (run (.long n) t a).isSome = true ↔
      (-2147483648 ≤ n ∧ n ≤ 2147483647) ∧ (-2147483648 ≤ a ∧ a ≤ 2147483647) ∧
        -32768 ≤ t ∧ t ≤ 32767 := by
  simp [run, fitsLong, and_assoc]

def emit (fee : Int) (_ : fee = 25) : String :=
  "Attribute VB_Name = \"Fee\"\n" ++
  "Option Explicit\n" ++
  "\n" ++
  "Public Function Charge(ByVal raw As Variant, ByRef total As Integer, ByRef attempts As Long) As Long\n" ++
  "    Dim units As Integer\n" ++
  "    On Error GoTo ConversionFailed\n" ++
  "    attempts = attempts + 1&\n" ++
  "    If IsNull(raw) Then\n" ++
  "        Charge = 94&\n" ++
  "        Exit Function\n" ++
  "    End If\n" ++
  "    If IsEmpty(raw) Then\n" ++
  "        units = 0\n" ++
  "    Else\n" ++
  "        units = CInt(raw)\n" ++
  "    End If\n" ++
  "    If 0 > units Then\n" ++
  "        Charge = 5&\n" ++
  "        Exit Function\n" ++
  "    End If\n" ++
  "    total = CInt(CLng(units) + " ++ toString fee ++ "&)\n" ++
  "    Charge = 0&\n" ++
  "    Exit Function\n" ++
  "ConversionFailed:\n" ++
  "    Charge = Err.Number\n" ++
  "End Function\n"

end ML50.ExtendedIR.VB6
