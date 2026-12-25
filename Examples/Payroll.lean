namespace Examples.Payroll

inductive EmploymentType where
  | fullTime
  | partTime (hourlyRate : Nat)
  | contractor (dailyRate : Nat)
  deriving Repr, BEq

structure PayrollInput where
  empType : EmploymentType
  baseMonthly : Nat
  overtimeHours : Nat
  overtimeRate : Nat
  taxPercent : Nat
  deduction : Nat
  deriving Repr, BEq

structure PaySlip where
  grossPay : Nat
  taxAmount : Nat
  netPay : Nat
  deriving Repr, BEq

def overtimePay (hours rate : Nat) : Nat :=
  hours * rate

def grossSalary (inp : PayrollInput) : Nat :=
  match inp.empType with
  | .fullTime => inp.baseMonthly + overtimePay inp.overtimeHours inp.overtimeRate
  | .partTime hourly => inp.baseMonthly + overtimePay inp.overtimeHours hourly
  | .contractor daily => daily + inp.baseMonthly

def calculatePaySlip (inp : PayrollInput) : PaySlip :=
  let gross := grossSalary inp
  let cappedTax := if inp.taxPercent <= 100 then inp.taxPercent else 100
  let tax := (gross * cappedTax) / 100
  let afterTax := gross - tax
  let net := afterTax - inp.deduction
  { grossPay := gross, taxAmount := tax, netPay := net }

theorem netPay_le_gross (inp : PayrollInput) :
    (calculatePaySlip inp).netPay ≤ (calculatePaySlip inp).grossPay := by
  unfold calculatePaySlip
  dsimp only
  omega

theorem taxAmount_le_gross (inp : PayrollInput) :
    (calculatePaySlip inp).taxAmount ≤ (calculatePaySlip inp).grossPay := by
  unfold calculatePaySlip
  dsimp only
  have hCap : (if inp.taxPercent ≤ 100 then inp.taxPercent else 100) ≤ 100 := by
    split <;> omega
  have hMul : grossSalary inp * (if inp.taxPercent ≤ 100 then inp.taxPercent else 100) ≤ grossSalary inp * 100 :=
    Nat.mul_le_mul_left _ hCap
  exact Nat.div_le_of_le_mul (Nat.le_trans hMul (Nat.le_of_eq (Nat.mul_comm _ _)))

end Examples.Payroll
