import Lean.Data.Json

namespace RF02

-- Pending request owned by a member. Result: status code, balance, approval audit count.
def authorized (role : String) (sameDept self : Bool) : Bool :=
  !self && (role == "admin" || (role == "manager" && sameDept))

def approve (role : String) (sameDept self : Bool) (balance days : Int) : List Int :=
  if authorized role sameDept self then
    if 0 < days ∧ days ≤ balance then [2, balance - days, 1] else [1, balance, 0]
  else [0, balance, 0]

theorem forbidden (role : String) (dept self : Bool) (b d : Int)
    (h : authorized role dept self = false) :
    approve role dept self b d = [0, b, 0] := by
  simp [approve, h]

theorem member_denied (dept self : Bool) (b d : Int) :
    approve "member" dept self b d = [0, b, 0] := by
  cases self <;> rfl

theorem self_denied (role : String) (dept : Bool) (b d : Int) :
    approve role dept true b d = [0, b, 0] := by
  rfl

theorem other_department_denied (b d : Int) :
    approve "manager" false false b d = [0, b, 0] := by
  rfl

theorem invalid_days (role : String) (dept self : Bool) (b d : Int)
    (h : authorized role dept self = true) (bad : d ≤ 0 ∨ b < d) :
    approve role dept self b d = [1, b, 0] := by
  have invalid : ¬(0 < d ∧ d ≤ b) := by omega
  simp [approve, h, invalid]

theorem exact_balance (role : String) (dept self : Bool) (b : Int)
    (h : authorized role dept self = true) (positive : 0 < b) :
    approve role dept self b b = [2, 0, 1] := by
  simp [approve, h, positive]

end RF02
