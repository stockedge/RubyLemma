import ML50.Policy

namespace Evaluation
open ML50.Policy (Decision)

def decideRequest (role amount : Int) : Decision :=
  if role < 1 ∨ role > 2 ∨ amount ≤ 0 ∨ amount > 750 then
    ⟨false, 0, false, 0⟩
  else
    let fee := amount / 10 + (if amount < 375 then 5 else 3)
    if role = 1 ∧ amount > 250 then ⟨true, fee, false, 0⟩
    else ⟨true, fee, true, amount + fee⟩
