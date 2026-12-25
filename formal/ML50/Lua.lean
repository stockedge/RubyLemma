import ML50.ExtendedIR

namespace ML50.ExtendedIR.Lua

inductive Value where
  | nil
  | flag (b : Bool)
  | integer (n : Int64)
  | floating
  | text
  deriving DecidableEq, Repr

def truth : Value → Bool
  | .nil => false
  | .flag b => b
  | _ => true

inductive Verdict where
  | shape
  | hole
  | wrongType
  | disabled
  | below
  | allowed
  deriving DecidableEq, Repr

structure Row where
  plain : Bool
  enabled : Value
  amount : Value
  limit : Value

abbrev Results := Bool × Verdict × Option Int64

def decideRow (r : Row) : Results :=
  if !r.plain then (false, .shape, none)
  else if r.amount == .nil || r.limit == .nil then (false, .hole, none)
  else match r.amount, r.limit with
    | .integer a, .integer b =>
      if !truth r.enabled then (false, .disabled, some a)
      else if a < b then (false, .below, some a)
      else (true, .allowed, some a)
    | _, _ => (false, .wrongType, none)

def accepts (r : Row) : Prop :=
  r.plain = true ∧ r.enabled ≠ .nil ∧ r.enabled ≠ .flag false ∧
  ∃ a b, r.amount = .integer a ∧ r.limit = .integer b ∧ b ≤ a

theorem truth_iff (v : Value) :
    truth v = true ↔ v ≠ .nil ∧ v ≠ .flag false := by
  cases v <;> simp [truth]

theorem accepts_iff (r : Row) : (decideRow r).1 = true ↔ accepts r := by
  obtain ⟨p,e,a,b⟩ := r
  cases p <;> simp [decideRow, accepts]
  cases a <;> cases b <;> simp
  rw [← and_assoc, ← truth_iff]
  cases truth e <;> simp
  split <;> simp_all

theorem missingSecond (e b : Value) :
    decideRow ⟨true,e,.nil,b⟩ = (false,.hole,none) := rfl

theorem zeroEnabled : truth (.integer 0) = true := rfl

theorem noFloatCoercion (e : Value) (b : Int64) :
    decideRow ⟨true,e,.floating,.integer b⟩ = (false,.wrongType,none) := rfl

def returns (x : Results) : List Value :=
  [.flag x.1, .text, (x.2.2.map Value.integer).getD .nil]

theorem arity (x : Results) : (returns x).length = 3 := rfl

theorem firstOnly (r : Row) : (returns (decideRow r)).head? = some (.flag true) ↔
    accepts r := by simp [returns, accepts_iff]

/-- Canonical spelling evaluates the inverse comparison on typed locals. -/
def emit : String := String.intercalate "\n" [
  "return function(row)",
  "  if type(row) ~= \"table\" or getmetatable(row) ~= nil then",
  "    return false, \"shape\", nil",
  "  end",
  "  local enabled, amount, limit = rawget(row, 1), rawget(row, 2), rawget(row, 3)",
  "  if amount == nil or limit == nil then return false, \"hole\", nil end",
  "  if math.type(amount) ~= \"integer\" or math.type(limit) ~= \"integer\" then",
  "    return false, \"wrongType\", nil",
  "  end",
  "  if not enabled then return false, \"disabled\", amount end",
  "  if limit > amount then return false, \"below\", amount end",
  "  return true, \"allowed\", amount",
  "end"]

end ML50.ExtendedIR.Lua
