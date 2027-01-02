import Lean.Data.Json

open Lean

namespace Rails.RequestKey

inductive Decision where
  | reject
  | unkeyed
  | keyed (key : String)
  deriving DecidableEq, Repr

def permitted (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-'

def valid (s : String) : Bool :=
  0 < s.length && s.length ≤ 64 && s.toList.all permitted

def classify : Option Json → Decision
  | none | some .null => .unkeyed
  | some (.str s) => if valid s then .keyed s else .reject
  | _ => .reject

theorem boolean_rejected (b : Bool) : classify (some (.bool b)) = .reject := rfl

theorem unkeyed_iff (k : Option Json) :
    classify k = .unkeyed ↔ k = none ∨ k = some .null := by
  cases k with
  | none => simp [classify]
  | some j => cases j <;> simp [classify] <;> split <;> simp

theorem keyed_iff (k : Option Json) (s : String) :
    classify k = .keyed s ↔ k = some (.str s) ∧
      0 < s.length ∧ s.length ≤ 64 ∧ ∀ c ∈ s.toList, permitted c = true := by
  cases k with
  | none => simp [classify]
  | some j =>
    cases j <;> simp [classify]
    split <;> simp_all [valid, and_assoc] <;> grind

def result (input : Json) : Except String Json := do
  let fields ← input.getObj?
  return match classify (fields.get? "idempotency_key") with
    | .reject => .str "reject"
    | .unkeyed => .str "unkeyed"
    | .keyed key => Json.mkObj [("keyed", .str key)]

end Rails.RequestKey

def main : IO Unit := do
  let data ← (← IO.getStdin).readToEnd
  let rows ← IO.ofExcept ((Json.parse data).bind Json.getArr?)
  if rows.isEmpty then throw (IO.userError "empty request batch")
  let results ← IO.ofExcept (rows.mapM Rails.RequestKey.result)
  IO.println (Json.arr results).compress
