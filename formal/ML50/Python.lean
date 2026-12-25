import ML50.Core

namespace ML50.Python

def fee : Expr :=
  .ite (.bin .and (.var "active")
    (.bin .and (.var "approvals")
      (.bin .and (.var "limit_present")
        (.bin .le (.var "amount") (.var "limit")))))
    (.bin .add (.bin .add (.bin .div (.var "amount") (.var "divisor"))
      (.bin .mod (.var "amount") (.var "divisor"))) (.var "bonus"))
    (.lit .none)

def bindings (active : Bool) (amount : Int) (limit : Option Int)
    (approvals : List Int) (divisor : Int) (bonus : Bool) : Env :=
  [("active", .bool active), ("amount", .int amount),
   ("limit_present", .bool limit.isSome), ("limit", (limit.map Val.int).getD .none), ("approvals", .list (approvals.map Val.int)),
   ("divisor", .int divisor), ("bonus", .bool bonus)]

def specification (active : Bool) (amount : Int) (limit : Option Int)
    (approvals : List Int) (divisor : Int) (bonus : Bool) : Outcome :=
  match limit with
  | none => .ok .none
  | some cap =>
    if active && !approvals.isEmpty && decide (amount ≤ cap) then
      if divisor = 0 then .err .divByZero
      else .ok (.int (amount.fdiv divisor + amount.fmod divisor + (if bonus then 1 else 0)))
    else .ok .none

theorem fee_correct (active : Bool) (amount : Int) (limit : Option Int)
    (approvals : List Int) (divisor : Int) (bonus : Bool) :
    eval pythonProfile 9 (bindings active amount limit approvals divisor bonus) fee =
    specification active amount limit approvals divisor bonus := by
  cases active <;> cases approvals <;> cases limit <;>
    simp [specification, fee, bindings, eval, lookupEnv, isTruthy, pythonProfile, logicalResult, logicalRight,
      toIntWithProfile, normalizeInt, intBounds, evalDiv, evalMod]
  rename_i head tail cap
  by_cases h : amount ≤ cap <;> by_cases hz : divisor = 0 <;> simp [h, hz]

-- Only available for the certified function and its closed binding layout.
private def render : Expr → Option String
  | .lit .none => some "None"
  | .var "limit_present" => some "(limit is not None)"
  | .var name => if ["active", "approvals", "amount", "limit", "bonus", "divisor"].contains name
                 then some name else none
  | .ite c t e => do return "(" ++ (← render t) ++ " if " ++ (← render c) ++ " else " ++ (← render e) ++ ")"
  | .bin op a b => do
    let token ← match op with
      | .add => some "+"
      | .div => some "//"
      | .mod => some "%"
      | .le => some "<="
      | .and => some "and"
      | _ => none
    return "(" ++ (← render a) ++ " " ++ token ++ " " ++ (← render b) ++ ")"
  | _ => none

def emitFee (expr : Expr) (_ : expr = fee) : Option String := do
  let body ← render expr
  return "def fee(active: bool, amount: int, limit: int | None, approvals: list[int], divisor: int, bonus: bool) -> int | None:\n" ++
    "    if not (type(active) is bool and type(bonus) is bool and type(amount) is int and type(divisor) is int\n" ++
    "            and (limit is None or type(limit) is int) and type(approvals) is list\n" ++
    "            and all(type(x) is int for x in approvals)):\n" ++
    "        raise TypeError('outside certified domain')\n    return " ++ body

end ML50.Python
