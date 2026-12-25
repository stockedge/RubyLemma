import ML50.Numeric
import ML50.ExtendedIR

namespace ML50.ExtendedIR.JavaScript

inductive Id where
  | number (bits : UInt64)
  | bigint (value : Int)
  | undef | null
  deriving DecidableEq

inductive Cost where
  | undef | null | empty | space | zero | one | two | negative | malformed
  | bigint (value : Int)
  deriving DecidableEq

inductive Guard where
  | active | same | truthy | nonnegative | within
  deriving DecidableEq

inductive Result where
  | allow | deny | missing | revoked | syntaxError | typeError
  deriving DecidableEq

def checked : List Guard := [.active, .same, .truthy, .nonnegative, .within]

def equalNumber (a b : UInt64) : Bool :=
  match ML50.Numeric.classify a, ML50.Numeric.classify b with
  | .nan, _ | _, .nan => false
  | .zero _, .zero _ => true
  | _, _ => a == b

def strictEqual : Id → Id → Bool
  | .number a, .number b => equalNumber a b
  | .bigint a, .bigint b => a == b
  | .undef, .undef | .null, .null => true
  | _, _ => false

def truthy : Cost → Bool
  | .undef | .null | .empty => false
  | .bigint n => n != 0
  | _ => true

def convert : Cost → Except Result Int
  | .undef | .null => .error .typeError
  | .malformed => .error .syntaxError
  | .negative => .ok (-5)
  | .one => .ok 1
  | .two => .ok 2
  | .bigint n => .ok n
  | _ => .ok 0

def test (active same : Bool) (cost : Cost) (quota : Int) : Guard → Except Result Bool
  | .active => .ok active
  | .same => .ok same
  | .truthy => .ok (truthy cost)
  | .nonnegative => do return decide ((← convert cost) ≥ 0)
  | .within => do return decide (quota - (← convert cost) ≥ 0)

def chain (f : Guard → Except Result Bool) : List Guard → Result
  | [] => .allow
  | g :: rest =>
    match f g with
    | .ok true => chain f rest
    | .ok false => .deny
    | .error e => e

def run (plan : List Guard) (active : Bool) (id expected : Id) (cost : Cost) (quota : Int) : Result :=
  match id with
  | .undef => .missing
  | .null => .revoked
  | key => chain (test active (strictEqual key expected) cost quota) plan

theorem mixed_ne (bits : UInt64) (n : Int) :
    strictEqual (.number bits) (.bigint n) = false := rfl

theorem nan_ne (bits : UInt64) (h : ML50.Numeric.classify bits = .nan) :
    equalNumber bits bits = false := by simp [equalNumber, h]

theorem signed_zero : equalNumber 0 9223372036854775808 = true := by decide +kernel

theorem short_circuit (s : Bool) (c : Cost) (q : Int) :
    chain (test false s c q) checked = .deny := rfl

theorem mismatch (c : Cost) (q : Int) :
    chain (test true false c q) checked = .deny := rfl

theorem falsy (c : Cost) (q : Int) (h : truthy c = false) :
    chain (test true true c q) checked = .deny := by simp [chain, checked, test, h]

theorem malformed (q : Int) :
    chain (test true true .malformed q) checked = .syntaxError := rfl

theorem authorization (c : Cost) (q n : Int) (h : truthy c = true) (coerce : convert c = .ok n) :
    chain (test true true c q) checked = .allow ↔ 0 ≤ n ∧ n ≤ q := by
  simp [chain, checked, test, h, coerce, Bind.bind, Except.bind]
  by_cases a : 0 ≤ n <;> by_cases b : n ≤ q <;> simp [a, b, Pure.pure, Except.pure]

def render : Guard → String
  | .active => "active"
  | .same => "id === expected"
  | .truthy => "!!cost"
  | .nonnegative => "BigInt(cost) >= 0n"
  | .within => "quota - BigInt(cost) >= 0n"

def emit (plan : List Guard) (_ : plan = checked) : String :=
  "export function authorize(active, id, expected, cost, quota) {\n" ++
  "  const numeric = x => typeof x === 'number' || typeof x === 'bigint';\n" ++
  "  if (typeof active !== 'boolean' || (!numeric(id) && id !== undefined && id !== null) ||\n" ++
  "      !numeric(expected) || typeof quota !== 'bigint' || (typeof cost !== 'bigint' &&\n" ++
  "      ![undefined, null, '', ' ', '0', '01', '2', '-5', '1.5'].includes(cost))) throw new TypeError('domain');\n" ++
  "  if (id === undefined) return 'missing';\n  if (id === null) return 'revoked';\n" ++
  "  return " ++ String.intercalate " && " (plan.map render) ++ " ? 'allow' : 'deny';\n}\n"

end ML50.ExtendedIR.JavaScript
