import ML50.ExtendedIR

namespace ML50.ExtendedIR.JavaPolicy

structure Plan where
  member : Nat
  reviewer : Nat
  increment : Nat
  threshold : Int
  deriving DecidableEq

def checked : Plan := ⟨3, 2, 1, 0⟩

inductive Role where
  | member | reviewer
  deriving DecidableEq

structure Request where
  role : Option Role
  name : Option (List UInt16)
  points : Int
  divisor : Int
  balance : Int

inductive Result where
  | nullPointer | arithmetic | denied
  | decision (allowed : Bool) (score total : Int)
  deriving DecidableEq

def wrap (half n : Int) := (n + half) % (2 * half) - half

def calculate (p : Plan) (x d b : Int) : Result :=
  if d = 0 then .arithmetic else
    let score := wrap 2147483648 ((wrap 2147483648 (x + p.increment)).tdiv d)
    let total := wrap 9223372036854775808 (b + score)
    .decision (decide (total ≥ p.threshold)) score total

def minimum (p : Plan) : Role → Nat
  | .member => p.member
  | .reviewer => p.reviewer

def run (p : Plan) : Option Request → Result
  | none => .nullPointer
  | some r =>
    match r.name, r.role with
    | some units, some role =>
        if units.length < minimum p role then .denied
        else calculate p r.points r.divisor r.balance
    | _, _ => .nullPointer

theorem wrap_range (half n : Int) (h : 0 < half) :
    -half ≤ wrap half n ∧ wrap half n < half := by
  have h₁ := Int.emod_nonneg (n + half) (show 2 * half ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos (n + half) (show 0 < 2 * half by omega)
  unfold wrap
  omega

theorem wrap_identity (half n : Int) (lo : -half ≤ n) (hi : n < half) :
    wrap half n = n := by
  unfold wrap
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem wrap_period (half n : Int) : wrap half (n + 2 * half) = wrap half n := by
  unfold wrap
  rw [show n + 2 * half + half = n + half + 2 * half by omega, Int.add_emod_right]

theorem normalize32 (x : Int) :
    normalizeInt javaProfile x = .ok (.int (wrap 2147483648 x)) := by
  change (if -2147483648 ≤ x ∧ x ≤ 2147483647 then Outcome.ok (.int x)
    else .ok (.int ((x - -2147483648).fmod 4294967296 + -2147483648))) = _
  split
  · rw [wrap_identity _ _ (by omega) (by omega)]
  · rw [Int.fmod_eq_emod_of_nonneg _ (by decide)]
    simp [wrap, Int.sub_eq_add_neg]

theorem normalize64 (x : Int) :
    normalizeInt { javaProfile with intWidth := .signed64 } x =
      .ok (.int (wrap 9223372036854775808 x)) := by
  change (if -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 then Outcome.ok (.int x)
    else .ok (.int ((x - -9223372036854775808).fmod 18446744073709551616 + -9223372036854775808))) = _
  split
  · rw [wrap_identity _ _ (by omega) (by omega)]
  · rw [Int.fmod_eq_emod_of_nonneg _ (by decide)]
    simp [wrap, Int.sub_eq_add_neg]

theorem division32 (x d : Int) :
    evalDiv javaProfile x d = if d = 0 then .err .divByZero
      else .ok (.int (wrap 2147483648 (x.tdiv d))) := by
  change (if d = 0 then Outcome.err .divByZero else normalizeInt javaProfile (x.tdiv d)) = _
  simp [normalize32]

theorem null_name (r : Request) (missing : r.name = none) :
    run checked (some r) = .nullPointer := by simp [run, missing]

theorem short_name (role : Role) (units : List UInt16) (x d b : Int)
    (short : units.length < minimum checked role) :
    run checked (some ⟨some role, some units, x, d, b⟩) = .denied := by simp [run, short]

theorem dispatch_pair (x b : Int) :
    run checked (some ⟨some .member, some [0xd83d, 0xde00], x, 0, b⟩) = .denied ∧
    run checked (some ⟨some .reviewer, some [0xd83d, 0xde00], x, 0, b⟩) = .arithmetic := by
  constructor <;> rfl

theorem decision_correct (role : Role) (units : List UInt16) (x d b : Int)
    (longEnough : minimum checked role ≤ units.length) (nz : d ≠ 0) :
    let score := wrap 2147483648 ((wrap 2147483648 (x + 1)).tdiv d)
    let total := wrap 9223372036854775808 (b + score)
    run checked (some ⟨some role, some units, x, d, b⟩) =
      .decision (decide (0 ≤ total)) score total := by
  simp [run, Nat.not_lt.mpr longEnough, calculate, nz]
  simp [checked]

theorem min_div_neg_one :
    calculate checked 2147483647 (-1) 0 = .decision false (-2147483648) (-2147483648) := by decide +kernel

def emit (p : Plan) (_ : p = checked) : String :=
  "final class Policy {\n    enum Role {\n" ++
  "        MEMBER { int minimum() { return " ++ toString p.member ++ "; } },\n" ++
  "        REVIEWER { int minimum() { return " ++ toString p.reviewer ++ "; } };\n" ++
  "        abstract int minimum();\n    }\n" ++
  "    record Request(Role role, String name, int points, int divisor, long balance) {}\n" ++
  "    static String authorize(Request r) {\n" ++
  "        if (r.name().length() < r.role().minimum()) return \"deny\";\n" ++
  "        int score = (r.points() + " ++ toString p.increment ++ ") / r.divisor();\n" ++
  "        long total = r.balance() + score;\n" ++
  "        return (total >= " ++ toString p.threshold ++ " ? \"allow \" : \"deny \") + score + \" \" + total;\n    }\n" ++
  "    static String guarded(int present, int role, String name, long x, long d, long b) {\n" ++
  "        if (present < 0 || present > 1 || role < -1 || role > 1 || (int)x != x || (int)d != d) return \"guard\";\n" ++
  "        Role r = role < 0 ? null : Role.values()[role];\n" ++
  "        return authorize(present == 0 ? null : new Request(r, name, (int)x, (int)d, b));\n    }\n}\n"

end ML50.ExtendedIR.JavaPolicy
