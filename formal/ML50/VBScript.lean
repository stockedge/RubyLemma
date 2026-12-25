import ML50.ExtendedIR

namespace ML50.ExtendedIR.VBScript

inductive Variant where
  | empty | null | flag (b : Bool) | numericText | badText | small (v : Int16) | wide (v : Int32)
  deriving DecidableEq, Repr

def tag : Variant → Nat
  | .empty => 0
  | .null => 1
  | .small _ => 2
  | .wide _ => 3
  | .flag _ => 11
  | _ => 8

def cint (n : Int) : Except Nat Int :=
  if -32768 ≤ n ∧ n ≤ 32767 then .ok n else .error 6

def coerce : Variant → Except Nat Int
  | .empty => .ok 0
  | .null => .error 94
  | .flag true => .ok (-1)
  | .flag false => .ok 0
  | .numericText => .ok 12
  | .badText => .error 13
  | .small n => .ok n.toInt
  | .wide n => cint n.toInt

inductive Status where
  | missing | input (err : Nat) | sumError (err : Nat) | limit | ok
  deriving DecidableEq, Repr

def commit (bound balance change : Int) : Status × Int :=
  match cint (balance + change) with
  | .error e => (.sumError e, balance)
  | .ok total => if total > bound then (.limit,balance) else (.ok,total)

def run (bound balance : Int) (x : Variant) : Status × Int :=
  if x == .null then (.missing,balance)
  else match coerce x with
    | .error e => (.input e,balance)
    | .ok n => commit bound balance n

theorem noWrite (b s : Int) (x : Variant) (h : (run b s x).1 ≠ .ok) :
    (run b s x).2 = s := by
  unfold run at *
  split <;> simp_all
  split <;> simp_all
  unfold commit at *
  split <;> simp_all
  split <;> simp_all

theorem accepted (b s n t : Int) :
    commit b s n = (.ok,t) ↔ t = s + n ∧ -32768 ≤ t ∧ t ≤ 32767 ∧ t ≤ b := by
  by_cases h : -32768 ≤ s+n ∧ s+n ≤ 32767
  · simp [commit,cint,h]
    split <;> simp <;> omega
  · simp [commit,cint,h]
    omega

theorem emptyVsNull (b s : Int) :
    (run b s .empty).1 ≠ (run b s .null).1 := by
  change (commit b s 0).1 ≠ Status.missing
  unfold commit
  split <;> simp
  split <;> simp

theorem resumeNext (b s : Int) : run b s .badText = (.input 13,s) := rfl

theorem overflowPriority : run 200 32767 (.small 1) = (.sumError 6,32767) := rfl

def emit (limit : Nat) : String := String.intercalate "\n" [
  "Function Charge(ByVal item, ByRef balance)",
  "  Dim n, nextValue, failure",
  "  If IsNull(item) Then",
  "    Charge = \"null\"",
  "    Exit Function",
  "  End If",
  "  On Error Resume Next",
  "  Err.Clear",
  "  n = CInt(item)",
  "  failure = Err.Number",
  "  Err.Clear",
  "  If failure <> 0 Then",
  "    Charge = \"input\" & CStr(failure)",
  "    Exit Function",
  "  End If",
  "  nextValue = CInt(CLng(balance) + CLng(n))",
  "  failure = Err.Number",
  "  Err.Clear",
  "  On Error GoTo 0",
  "  If failure <> 0 Then",
  "    Charge = \"sum\" & CStr(failure)",
  "  ElseIf " ++ toString limit ++ " < nextValue Then",
  "    Charge = \"limit\"",
  "  Else",
  "    balance = nextValue",
  "    Charge = \"ok\"",
  "  End If",
  "End Function"]

end ML50.ExtendedIR.VBScript
