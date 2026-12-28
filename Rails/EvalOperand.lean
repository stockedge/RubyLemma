namespace EvalOperand

inductive Value where
  | int (n : Int)
  | bool (b : Bool)

abbrev Frames := List (List (Option Value))

inductive Comparison where
  | lt | le | gt | ge | eq | neq

def compare : Comparison → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => decide (a = b)
  | .neq, a, b => decide (a ≠ b)

inductive IntegerStep where
  | succ | next | pred

def IntegerStep.apply (n : Int) : IntegerStep → Int
  | .succ | .next => n + 1
  | .pred => n - 1

inductive Op where
  | step (method : IntegerStep)
  | interval (lo hi : Option Int) (exclusive : Bool)
  | get (depth index : Nat)
  | push (n : Int)
  | add | sub | mul | floorDiv | floorMod
  | negate | positive | magnitude | modTwo
  | cmp (kind : Comparison)

def readSlot (frames : Frames) (depth index : Nat) : Option Value := do
  let frame ← frames[depth]?
  if index < 3 || frame.length + 2 < index then none
  else (frame[frame.length + 2 - index]?).join

def run (frames : Frames) : List Op → List Value → Option Bool
  | .interval lo hi excl :: rest, .int n :: s =>
    let lower := match lo with
      | none => true
      | some l => decide (l ≤ n)
    let upper := match hi with
      | none => true
      | some h => if excl then decide (n < h) else decide (n ≤ h)
    run frames rest (.bool (lower && upper) :: s)
  | [], [.bool b] => some b
  | .get d i :: rest, s => (readSlot frames d i).bind fun v => run frames rest (v :: s)
  | .push n :: rest, s => run frames rest (.int n :: s)
  | .add :: rest, .int b :: .int a :: s => run frames rest (.int (a + b) :: s)
  | .step op :: rest, .int n :: s => run frames rest (.int (op.apply n) :: s)
  | .magnitude :: rest, .int n :: s => run frames rest (.int (Int.ofNat n.natAbs) :: s)
  | .negate :: rest, .int n :: s => run frames rest (.int (-n) :: s)
  | .modTwo :: rest, .int n :: s => run frames rest (.int (n % 2) :: s)
  | .positive :: rest, .int n :: s => run frames rest (.int n :: s)
  | .sub :: rest, .int b :: .int a :: s => run frames rest (.int (a - b) :: s)
  | .floorDiv :: rest, .int b :: .int a :: s =>
    if b == 0 then none else run frames rest (.int (Int.fdiv a b) :: s)
  | .floorMod :: rest, .int b :: .int a :: s =>
    if b == 0 then none else run frames rest (.int (Int.fmod a b) :: s)
  | .mul :: rest, .int b :: .int a :: s => run frames rest (.int (a * b) :: s)
  | .cmp op :: rest, .int b :: .int a :: s => run frames rest (.bool (compare op a b) :: s)
  | _, _ => none

theorem integerSteps (frames : Frames) (methods : List IntegerStep) (n : Int)
    (stack : List Value) (rest : List Op) :
    run frames (methods.map Op.step ++ rest) (.int n :: stack) =
      run frames rest (.int (methods.foldl IntegerStep.apply n) :: stack) := by
  induction methods generalizing n with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, List.cons_append, List.foldl_cons, run]
    exact ih _

theorem zeroDivisorStops (f : Frames) (x : Int) (rest : List Op) (s : List Value) :
    run f (.floorDiv :: rest) (.int 0 :: .int x :: s) = none ∧
    run f (.floorMod :: rest) (.int 0 :: .int x :: s) = none := by
  constructor <;> rfl

theorem parityGuard (f : Frames) (x : Int) :
    (run f [.modTwo, .push 0, .cmp .eq] [.int x] = some true ↔ ∃ k : Int, x = 2*k) ∧
    (run f [.modTwo, .push 1, .cmp .eq] [.int x] = some true ↔ ∃ k : Int, x = 2*k+1) := by
  simp only [run, compare, Option.some.injEq, decide_eq_true_eq]
  constructor <;> constructor
  · intro h; exact ⟨x / 2, by omega⟩
  · rintro ⟨k,h⟩; omega
  · intro h; exact ⟨x / 2, by omega⟩
  · rintro ⟨k,h⟩; omega

theorem compareSlots (f : Frames) (d i e j : Nat) (a b : Int) (op : Comparison)
    (ha : readSlot f d i = some (.int a)) (hb : readSlot f e j = some (.int b)) :
    run f [.get d i, .get e j, .cmp op] [] = some (compare op a b) := by
  simp [run,ha,hb]

theorem missingSlot (f : Frames) (d i : Nat) (rest : List Op)
    (h : readSlot f d i = none) : run f (.get d i :: rest) [] = none := by
  simp [run,h]

theorem magnitude_lt (f : Frames) (d i : Nat) (x limit : Int)
    (h : readSlot f d i = some (.int x)) :
    run f [.get d i, .magnitude, .push limit, .cmp .lt] [] =
      some (decide (-limit < x ∧ x < limit)) := by
  simp only [run, h, Option.bind_some, compare]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  cases x <;> simp [Int.natAbs] <;> omega

end EvalOperand
