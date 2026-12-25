import ML50.ExtendedIR

namespace ML50.ExtendedIR.TypeScript

def safe : Int := 9007199254740991
def reserve : Int := 9007199254740993

inductive Role where
  | missing | anonymous | guest | invalid
  | member (credits : Int)
  | admin (quota : Int) (active : Bool)
  deriving Repr, DecidableEq

inductive Decision where
  | missing | anonymous | invalid | allow | deny
  deriving Repr, DecidableEq

def valid (v : Int) : Bool := decide (0 ≤ v ∧ v ≤ safe)

def permit (floor : Nat) (r : Role) (cost : Option Int) : Decision :=
  match cost with
  | none => .invalid
  | some c =>
    if !valid c then .invalid else
    match r with
    | .missing => .missing
    | .anonymous => .anonymous
    | .invalid => .invalid
    | .guest => .deny
    | .member x =>
      if !valid x then .invalid
      else if x - c ≥ (floor : Int) then .allow else .deny
    | .admin q active =>
      if active && decide (q ≥ c + reserve) then .allow else .deny

def authorized (floor : Nat) (r : Role) (c : Int) : Prop :=
  0 ≤ c ∧ c ≤ safe ∧
    match r with
    | .member x => c + (floor : Int) ≤ x ∧ x ≤ safe
    | .admin q a => a = true ∧ c + reserve ≤ q
    | _ => False

theorem iff_spec (f : Nat) (r : Role) (c : Int) :
    permit f r (some c) = .allow ↔ authorized f r c := by
  cases r <;> simp [permit,authorized,valid]
  all_goals repeat' split
  all_goals simp_all <;> omega

theorem exactSubtraction (x c : Int) (hx : valid x) (hc : valid c) :
    -safe ≤ x - c ∧ x - c ≤ safe := by
  simp [valid] at *
  omega

theorem erasedCost (f : Nat) (r : Role) : permit f r none = .invalid := rfl

theorem nullish (f : Nat) :
    permit f .missing (some 0) ≠ permit f .anonymous (some 0) := by simp [permit,valid,safe]

theorem precisionBoundary :
    permit 10 (.admin 9007199254740992 true) (some 0) = .deny ∧
    permit 10 (.admin 9007199254740993 true) (some 0) = .allow := by decide

def emit (f : Nat) : String := String.intercalate "\n" [
  "type Role =",
  "  | { kind: \"guest\" }",
  "  | { kind: \"member\"; credits: number }",
  "  | { kind: \"admin\"; quota: bigint; active: boolean };",
  "",
  "export function permit(role: Role | null | undefined, cost: number): string {",
  "  if (!Number.isSafeInteger(cost) || cost < 0) return \"invalid\";",
  "  if (role === undefined) return \"missing\";",
  "  if (role === null) return \"anonymous\";",
  "  if (typeof role !== \"object\" || Array.isArray(role)) return \"invalid\";",
  "  switch (role.kind) {",
  "    case \"guest\": return \"deny\";",
  "    case \"member\":",
  "      if (!Number.isSafeInteger(role.credits) || role.credits < 0) return \"invalid\";",
  "      return " ++ toString f ++ " <= role.credits - cost ? \"allow\" : \"deny\";",
  "    case \"admin\":",
  "      if (typeof role.quota !== \"bigint\" || typeof role.active !== \"boolean\") return \"invalid\";",
  "      return role.active && role.quota >= BigInt(cost) + 9007199254740993n ? \"allow\" : \"deny\";",
  "    default: return \"invalid\";",
  "  }",
  "}"]

end ML50.ExtendedIR.TypeScript
