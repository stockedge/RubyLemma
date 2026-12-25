import ML50.ExtendedIR

namespace ML50.ExtendedIR.VisualBasic

structure Plan where
  divisor : Nat
  tenths : Nat
  minimum : Nat
  deriving DecidableEq

def checked : Plan := ⟨2, 25, 1⟩

inductive Result where
  | missing | denied | overflow | divideByZero
  | decision (allow : Bool) (whole : Int)
  deriving DecidableEq

def fits (x : Int) : Prop := -2147483648 ≤ x ∧ x ≤ 2147483647
instance (x : Int) : Decidable (fits x) := by unfold fits; infer_instance

def calculate (p : Plan) (total units : Int) : Result :=
  if ¬fits total then .overflow
  else if units = 0 then .divideByZero
  else if total = -2147483648 ∧ units = -1 then .overflow
  else
    let whole := total.tdiv units
    .decision (decide (10 * total ≥ (p.tenths : Int) * p.divisor ∧ whole ≥ p.minimum)) whole

def run (p : Plan) (code : Option String) (amount : Option Int) (adj units : Int) : Result :=
  if code.getD "" = "" then .missing
  else if code.getD "" ≠ "OK" then .denied
  else match amount with
    | none => .denied
    | some value => calculate p (value + adj) units

theorem empty_equivalent (a : Option Int) (x u : Int) :
    run checked none a x u = run checked (some "") a x u := rfl

theorem binary_case (a : Option Int) (x u : Int) :
    run checked (some "ok") a x u = .denied := by simp [run]

theorem absent_skips (x u : Int) :
    run checked (some "OK") none x u = .denied := by simp [run]

theorem overflow_first (a x u : Int) (bad : ¬fits (a+x)) :
    run checked (some "OK") (some a) x u = .overflow := by simp [run, calculate, bad]

theorem zero_units (n : Int) (ok : fits n) :
    calculate checked n 0 = .divideByZero := by simp [calculate, ok]

theorem minimum_overflow : calculate checked (-2147483648) (-1) = .overflow := by decide +kernel

theorem exact_half_bound (x : Int) (ok : fits x) : x.natAbs ≤ 2^53 := by
  unfold fits at ok
  omega

theorem division_distinct :
    exactNumberDiv 5 2 = .ok (.half 5) ∧ (5 : Int).tdiv 2 = 2 ∧ (-5 : Int).tdiv 2 = -2 := by
  exact ⟨rfl, rfl, rfl⟩

theorem decision_correct (a x u : Int) (ok : fits (a+x)) (nz : u ≠ 0)
    (safe : ¬(a+x = -2147483648 ∧ u = -1)) :
    run checked (some "OK") (some a) x u =
      .decision (decide (a+x ≥ 5 ∧ (a+x).tdiv u ≥ 1)) ((a+x).tdiv u) := by
  have threshold : (50 ≤ 10 * (a + x)) ↔ 5 ≤ a + x := by omega
  simp [run, calculate, checked, ok, nz, safe, threshold]

def emit (p : Plan) (_ : p = checked) : String :=
  "Option Strict On\nOption Compare Binary\nOption Explicit On\nPublic Module Decision\n" ++
  "    Public Function Decide(code As String, amount As Integer?, adjustment As Integer, units As Integer) As String\n" ++
  "        If code = \"\" Then Return \"missing\"\n" ++
  "        If code <> \"OK\" OrElse Not amount.HasValue Then Return \"deny\"\n" ++
  "        Dim total As Integer = amount.Value + adjustment\n" ++
  s!"        Dim half As Double = total / {p.divisor}\n" ++
  "        Dim whole As Integer = total \\ units\n" ++
  s!"        Return If(half >= {p.tenths / 10}.{p.tenths % 10} AndAlso whole >= {p.minimum}, \"allow \", \"deny \") & whole.ToString()\n" ++
  "    End Function\n" ++
  "    Private Function Fits(n As Long) As Boolean\n" ++
  "        Return n >= Integer.MinValue AndAlso n <= Integer.MaxValue\n    End Function\n" ++
  "    Public Function Guarded(code As String, amount As Long?, adjustment As Long, units As Long) As String\n" ++
  "        If (amount.HasValue AndAlso Not Fits(amount.Value)) OrElse Not Fits(adjustment) OrElse Not Fits(units) Then Throw New System.ArgumentOutOfRangeException()\n" ++
  "        Dim value As Integer? = Nothing\n        If amount.HasValue Then value = CInt(amount.Value)\n" ++
  "        Return Decide(code, value, CInt(adjustment), CInt(units))\n    End Function\nEnd Module\n"

end ML50.ExtendedIR.VisualBasic
