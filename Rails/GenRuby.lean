import Std

namespace GenRuby

-- Int.negSucc n represents the infinite bitwise complement of n.
def intAnd : Int → Int → Int
  | Int.ofNat a, Int.ofNat b => Int.ofNat (Nat.land a b)
  | Int.ofNat a, Int.negSucc b => Int.ofNat (a - Nat.land a b)
  | Int.negSucc a, Int.ofNat b => Int.ofNat (b - Nat.land a b)
  | Int.negSucc a, Int.negSucc b => Int.negSucc (Nat.lor a b)

def intOr : Int → Int → Int
  | Int.ofNat a, Int.ofNat b => Int.ofNat (Nat.lor a b)
  | Int.ofNat a, Int.negSucc b => Int.negSucc (b - Nat.land b a)
  | Int.negSucc a, Int.ofNat b => Int.negSucc (a - Nat.land a b)
  | Int.negSucc a, Int.negSucc b => Int.negSucc (Nat.land a b)

inductive Expr where
  | lit (n : Int)
  | var
  | add (a b : Expr)
  | sub (a b : Expr)
  | minimum (a b : Expr)
  | maximum (a b : Expr)
  | mul (a b : Expr)
  | bitAnd (a b : Expr)
  | bitOr (a b : Expr)
  | neg (a : Expr)
  | magnitude (a : Expr)
  | quot (a b : Expr)
  | rem (a b : Expr)
  | forkJoin (a b : Expr)

open Expr

def eval (s : Bool) (x : Int) : Expr → Int
  | lit n => n
  | var => x
  | add a b => eval s x a + eval s x b
  | sub a b => eval s x a - eval s x b
  | minimum a b => min (eval s x a) (eval s x b)
  | maximum a b => max (eval s x a) (eval s x b)
  | mul a b => eval s x a * eval s x b
  | bitAnd a b => intAnd (eval s x a) (eval s x b)
  | bitOr a b => intOr (eval s x a) (eval s x b)
  | neg a => -(eval s x a)
  | magnitude a => (eval s x a).natAbs
  | quot a b => eval s x a / eval s x b
  | rem a b => eval s x a % eval s x b
  | forkJoin a b =>
      if s then eval s x a + eval s x b
      else eval s x b + eval s x a

def compile : Expr → Int → Int
  | lit n, _ => n
  | var, x => x
  | add a b, x => compile a x + compile b x
  | sub a b, x => compile a x - compile b x
  | minimum a b, x => min (compile a x) (compile b x)
  | maximum a b, x => max (compile a x) (compile b x)
  | mul a b, x => compile a x * compile b x
  | bitAnd a b, x => intAnd (compile a x) (compile b x)
  | bitOr a b, x => intOr (compile a x) (compile b x)
  | neg a, x => -(compile a x)
  | magnitude a, x => (compile a x).natAbs
  | quot a b, x => compile a x / compile b x
  | rem a b, x => compile a x % compile b x
  | forkJoin a b, x => compile a x + compile b x

theorem compiler_correct (s : Bool) (e : Expr) (x : Int) :
    eval s x e = compile e x := by
  induction e generalizing x with
  | lit n => rfl
  | var => rfl
  | add a b iha ihb =>
      simp [eval, compile, iha x, ihb x]
  | sub a b iha ihb =>
      simp [eval, compile, iha x, ihb x]
  | neg a ih | magnitude a ih => simp [eval, compile, ih x]
  | minimum a b iha ihb | maximum a b iha ihb
  | bitAnd a b iha ihb | bitOr a b iha ihb
  | mul a b iha ihb | rem a b iha ihb | quot a b iha ihb =>
      simp [eval, compile, iha x, ihb x]
  | forkJoin a b iha ihb =>
      cases s with
      | true =>
          simp [eval, compile, iha x, ihb x]
      | false =>
          change eval false x b + eval false x a = compile a x + compile b x
          rw [ihb x, iha x]
          exact Int.add_comm _ _

theorem schedules_equal (e : Expr) (x : Int) :
    eval true x e = eval false x e := by
  exact (compiler_correct true e x).trans (compiler_correct false e x).symm

/-- Normalized integer instructions. A fork pushes both pure task results in
    completion order. Joining adds them only after both pushes. -/
inductive Op where
  | arg | push (n : Int) | plus | minus | times | minimum | maximum | bitAnd | bitOr | negate | magnitude | modulo | divide

def run (x : Int) : List Op → List Int → Option (List Int)
  | [], st => some st
  | .arg :: rest, st => run x rest (x :: st)
  | .push n :: rest, st => run x rest (n :: st)
  | .plus :: rest, b :: a :: st => run x rest ((a + b) :: st)
  | .minus :: rest, b :: a :: st => run x rest ((a - b) :: st)
  | .minimum :: rest, b :: a :: st => run x rest (min a b :: st)
  | .maximum :: rest, b :: a :: st => run x rest (max a b :: st)
  | .times :: rest, b :: a :: st => run x rest ((a * b) :: st)
  | .bitAnd :: rest, b :: a :: st => run x rest ((intAnd a b) :: st)
  | .bitOr :: rest, b :: a :: st => run x rest ((intOr a b) :: st)
  | .negate :: rest, a :: st => run x rest ((-a) :: st)
  | .magnitude :: rest, a :: st => run x rest ((a.natAbs : Int) :: st)
  | .divide :: rest, b :: a :: st => run x rest ((a / b) :: st)
  | .modulo :: rest, b :: a :: st => run x rest ((a % b) :: st)
  | _, _ => none

def emit (s : Bool) : Expr → List Op → List Op
  | .var, k => .arg :: k
  | .lit n, k => .push n :: k
  | .add a b, k => emit s a (emit s b (.plus :: k))
  | .sub a b, k => emit s a (emit s b (.minus :: k))
  | .minimum a b, k => emit s a (emit s b (.minimum :: k))
  | .maximum a b, k => emit s a (emit s b (.maximum :: k))
  | .mul a b, k => emit s a (emit s b (.times :: k))
  | .bitAnd a b, k => emit s a (emit s b (.bitAnd :: k))
  | .bitOr a b, k => emit s a (emit s b (.bitOr :: k))
  | .neg a, k => emit s a (.negate :: k)
  | .magnitude a, k => emit s a (.magnitude :: k)
  | .quot a b, k => emit s a (emit s b (.divide :: k))
  | .rem a b, k => emit s a (emit s b (.modulo :: k))
  | .forkJoin a b, k =>
    if s then emit s a (emit s b (.plus :: k)) else emit s b (emit s a (.plus :: k))

theorem stack_preservation (e : Expr) (s : Bool) (x : Int) (k : List Op) (st : List Int) :
    run x (emit s e k) st = run x k (eval s x e :: st) := by
  induction e generalizing k st with
  | var | lit => simp [emit, eval, run]
  | neg a ha | magnitude a ha => simp [emit, ha, run, eval]
  | minimum a b ha hb | maximum a b ha hb
  | add a b ha hb | sub a b ha hb | bitAnd a b ha hb | bitOr a b ha hb | mul a b ha hb | rem a b ha hb | quot a b ha hb =>
    simp [emit, ha, hb, run, eval]
  | forkJoin a b ha hb => cases s <;> simp [emit, ha, hb, run, eval]

theorem bytecode_correct (e : Expr) (s : Bool) (x : Int) :
    run x (emit s e []) [] = some [compile e x] := by
  rw [stack_preservation, compiler_correct]
  rfl

/-- Two independent stacks. Each transition schedules exactly one instruction.
    Neither worker can inspect the other stack. Join waits for both workers. -/
inductive Finishes (x : Int) :
    List Op → List Int → List Op → List Int → Int → Prop where
  | done (a b : Int) : Finishes x [] [a] [] [b] (a + b)
  | left {i l a a' r b z} : run x [i] a = some a' →
      Finishes x l a' r b z → Finishes x (i :: l) a r b z
  | right {i l a r b b' z} : run x [i] b = some b' →
      Finishes x l a r b' z → Finishes x l a (i :: r) b z

theorem run_step {x : Int} {i : Op} {a a' : List Int} (h : run x [i] a = some a')
    (k : List Op) : run x (i :: k) a = run x k a' := by
  cases i <;> cases a with
  | nil => simp [run] at h <;> subst a' <;> rfl
  | cons n ns =>
    cases ns <;> simp [run] at h <;> subst a' <;> rfl

theorem independent {x z : Int} {l r : List Op} {a b : List Int}
    (h : Finishes x l a r b z) :
    ∃ u v, run x l a = some [u] ∧ run x r b = some [v] ∧ z = u + v := by
  induction h with
  | done u v => exact ⟨u, v, rfl, rfl, rfl⟩
  | left step _ ih => rw [run_step step]; exact ih
  | right step _ ih => rw [run_step step]; exact ih

theorem all_interleavings (a b : Expr) (x z : Int)
    (h : Finishes x (emit true a []) [] (emit true b []) [] z) :
    z = compile (.forkJoin a b) x := by
  obtain ⟨u, v, hu, hv, hz⟩ := independent h
  rw [bytecode_correct] at hu hv
  simp at hu hv
  rw [compile, hu, hv, hz]

theorem step_exists {x : Int} {i : Op} {k : List Op} {st out : List Int}
    (h : run x (i :: k) st = some out) : ∃ next, run x [i] st = some next := by
  cases i <;> cases st with
  | nil => simp [run] at h ⊢
  | cons n ns => cases ns <;> simp [run] at h ⊢

theorem finish_right {x a b : Int} {r : List Op} {st : List Int}
    (h : run x r st = some [b]) : Finishes x [] [a] r st (a + b) := by
  induction r generalizing st with
  | nil => simp [run] at h; subst st; exact .done a b
  | cons i r ih =>
    obtain ⟨next, step⟩ := step_exists h
    rw [run_step step] at h
    exact .right step (ih h)

theorem finish_both {x a b : Int} {l r : List Op} {st : List Int}
    (hl : run x l st = some [a]) (hr : run x r [] = some [b]) :
    Finishes x l st r [] (a + b) := by
  induction l generalizing st with
  | nil => simp [run] at hl; subst st; exact finish_right hr
  | cons i l ih =>
    obtain ⟨next, step⟩ := step_exists hl
    rw [run_step step] at hl
    exact .left step (ih hl)

theorem join_exists (a b : Expr) (x : Int) :
    Finishes x (emit true a []) [] (emit true b []) [] (compile (.forkJoin a b) x) :=
  finish_both (bytecode_correct a true x) (bytecode_correct b true x)

/-- Integer-only YARV macro expansions preserve the stack continuation. -/
theorem run_succ (x a : Int) (k : List Op) (st : List Int) :
    run x (.push 1 :: .plus :: k) (a :: st) = run x k ((a + 1) :: st) := by
  simp only [run]

theorem run_shiftLeft (x a : Int) (n : Nat) (k : List Op) (st : List Int) :
    run x (.push (2 ^ n) :: .times :: k) (a :: st) = run x k ((a <<< n) :: st) := by
  simp only [run, Int.shiftLeft_eq]

theorem run_shiftRight (x a : Int) (n : Nat) (k : List Op) (st : List Int) :
    run x (.push (2 ^ n) :: .divide :: k) (a :: st) = run x k ((a >>> n) :: st) := by
  simp [run, Int.shiftRight_eq_div_pow]

/-- A nonempty integer array is represented by its prefix and final item. -/
theorem minimum_bound (x : Int) (last : Expr) (items : List Expr) (bound : Int) :
    bound ≤ compile (items.foldr Expr.minimum last) x ↔
      bound ≤ compile last x ∧ ∀ e ∈ items, bound ≤ compile e x := by
  induction items with
  | nil => simp
  | cons a items ih =>
    simp only [List.foldr_cons, compile, Int.le_min, ih, List.forall_mem_cons]
    exact ⟨fun ⟨ha, hl, ht⟩ => ⟨hl, ha, ht⟩, fun ⟨hl, ha, ht⟩ => ⟨ha, hl, ht⟩⟩

theorem maximum_bound (x : Int) (last : Expr) (items : List Expr) (bound : Int) :
    compile (items.foldr Expr.maximum last) x ≤ bound ↔
      compile last x ≤ bound ∧ ∀ e ∈ items, compile e x ≤ bound := by
  induction items with
  | nil => simp
  | cons a items ih =>
    simp only [List.foldr_cons, compile, Int.max_le, ih, List.forall_mem_cons]
    exact ⟨fun ⟨ha, hl, ht⟩ => ⟨hl, ha, ht⟩, fun ⟨hl, ha, ht⟩ => ⟨ha, hl, ht⟩⟩

end GenRuby
