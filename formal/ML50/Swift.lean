import ML50.GoFee

namespace ML50.ExtendedIR.Swift

inductive Role where | member | reviewer deriving DecidableEq

structure Plan where
  cap : Int
  visits : Nat
  deriving DecidableEq

def checked : Plan := ⟨500,1⟩
def wrapped (a b : Int) : Int := GoFee.wrap .w64 (a+b)
def safe (a b : Int) : Prop := -9223372036854775808 ≤ a+b ∧ a+b < 9223372036854775808

def add (a b : Int) : Option Int :=
  if -9223372036854775808 ≤ a+b ∧ a+b < 9223372036854775808 then some (a+b)
  else none

theorem trap_iff (a b : Int) :
    add a b = none ↔ a+b < -9223372036854775808 ∨ 9223372036854775808 ≤ a+b := by
  simp [add]
  omega

theorem no_trap (a b : Int) (h : safe a b) : add a b = some (wrapped a b) := by
  unfold wrapped
  rw [GoFee.wrap_identity .w64 _ h.1 h.2]
  exact ite_eq_left h

theorem wrap_bounds (a b : Int) :
    -9223372036854775808 ≤ wrapped a b ∧ wrapped a b < 9223372036854775808 :=
  GoFee.wrap_range .w64 (a+b)

structure Request where
  amount : Int
  audit : Nat

abbrev Heap := Nat → Nat

def update (p : Plan) (r : Request) (h : Heap) (delta : Int) : Request × Heap :=
  ({r with amount := wrapped r.amount delta},
    fun address => if address = r.audit then h address + p.visits else h address)

theorem copy_and_share (r : Request) (h : Heap) (d : Int) :
    let (copy, next) := update checked r h d
    copy.amount = wrapped r.amount d ∧ copy.audit = r.audit ∧
    next r.audit = h r.audit + 1 ∧ next copy.audit = h r.audit + 1 := by
  simp [update, checked]

theorem frame (r : Request) (h : Heap) (d : Int) (a : Nat) (ha : a ≠ r.audit) :
    (update checked r h d).2 a = h a := by simp [update, ha]

def approved (p : Plan) (role : Role) (n : Int) : Bool :=
  match role with
  | .member => decide (0 ≤ n ∧ n ≤ p.cap)
  | .reviewer => decide (0 ≤ n)

theorem role_difference (n : Int) :
    approved checked .member n ≠ approved checked .reviewer n ↔ 500 < n := by
  by_cases lo : 0 ≤ n
  · by_cases hi : n ≤ 500
    · simp [approved, checked, lo, hi, show ¬ 500 < n by omega]
    · simp [approved, checked, lo, hi, show 500 < n by omega]
  · simp [approved, checked, lo, show ¬ 500 < n by omega]

def decideRequest (p : Plan) (role : Option Role) (a d : Int) : String :=
  match role with
  | none => "missing"
  | some k =>
    let r : Request := ⟨a,0⟩
    let (copy,h) := update p r (fun _ => 0) d
    s!"{(approved p k copy.amount).toNat} {r.amount} {copy.amount} {h r.audit}"

theorem nil_exit (p : Plan) (a d : Int) : decideRequest p none a d = "missing" := rfl

def emit (p : Plan) (_ : p = checked) : String :=
  "enum Role { case member, reviewer }\n" ++
  "func valid(_ fields: [Substring]) -> (Int,Int,Int)? {\n" ++
  " guard fields.count == 3, let k = Int(fields[0]), k >= 0, k <= 2, let a = Int(fields[1]), let d = Int(fields[2]) else { return nil }\n" ++
  " return (k,a,d)\n}\n" ++
  "func decide(_ k: Role?, _ a: Int, _ d: Int) -> String {\n" ++
  " guard let role = k else { return \"missing\" }\n let value = a &+ d\n" ++
  " let ok = value >= 0 && (role == .reviewer || value <= " ++ toString p.cap ++ ")\n" ++
  " return \"\\(ok ? 1 : 0) \\(a) \\(value) " ++ toString p.visits ++ "\"\n}\n" ++
  "func checked(_ a: Int, _ b: Int) -> Int { b + a }\n"

end ML50.ExtendedIR.Swift
