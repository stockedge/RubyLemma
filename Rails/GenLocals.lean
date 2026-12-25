import Rails.GenRuby

namespace GenLocals

abbrev Env := Nat → Int
def put (env : Env) (i : Nat) (v : Int) : Env := fun j => if j = i then v else env j

inductive Bin where
  | add | sub | mul | minimum | maximum | bitAnd | bitOr | quot | rem

def Bin.apply : Bin → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .minimum, a, b => min a b
  | .maximum, a, b => max a b
  | .mul, a, b => a * b
  | .bitAnd, a, b => GenRuby.intAnd a b
  | .bitOr, a, b => GenRuby.intOr a b
  | .quot, a, b => a / b
  | .rem, a, b => a % b

inductive Expr where
  | lit (n : Int)
  | read (i : Nat)
  | neg (a : Expr)
  | magnitude (a : Expr)
  | binary (op : Bin) (a b : Expr)

inductive Cmp where
  | lt | le | gt | ge | eq | ne

def Cmp.test : Cmp → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => decide (a = b)
  | .ne, a, b => !decide (a = b)

inductive Guard where
  | atom (cmp : Cmp) (a b : Expr)
  | both (a b : Guard)
  | either (a b : Guard)

inductive Program where
  | earlyTest (g : Guard) (inv : Bool) (out : Cmp) (x y : Expr) (tail : Program)
  | early (g : Guard) (inverted result : Bool) (tail : Program)
  | predicate (cmp : Cmp) (a b : Expr)
  | split (i j : Nat) (cmp : Cmp) (a b yes no : Expr) (tail : Program)
  | choose (i : Nat) (cmp : Cmp) (a b yes no : Expr) (tail : Program)
  | ret (e : Expr)
  | pair (i j : Nat) (a b : Expr) (tail : Program)
  | assign (i : Nat) (e : Expr) (tail : Program)

inductive Op where
  | exitValue
  | testBool (cmp : Cmp)
  | dup | pop | negateBool
  | branchBool (onTrue : Bool) (offset : Nat)
  | compare (cmp : Cmp)
  | branchIf (cmp : Cmp) (offset : Nat)
  | exitCompare (cmp : Cmp)
  | exitBool (result : Bool)
  | branch (cmp : Cmp) (offset : Nat)
  | jump (offset : Nat)
  | push (v : Int)
  | load (i : Nat)
  | swap
  | store (i : Nat)
  | neg | magnitude
  | binary (op : Bin)

deriving instance DecidableEq for Bin, Cmp, Op

def eval (ρ : Env) : Expr → Int
  | .lit n => n
  | .read i => ρ i
  | .neg a => -(eval ρ a)
  | .magnitude a => (eval ρ a).natAbs
  | .binary op a b => op.apply (eval ρ a) (eval ρ b)

def Guard.test (env : Env) : Guard → Bool
  | .atom c a b => c.test (eval env a) (eval env b)
  | .both a b => a.test env && b.test env
  | .either a b => a.test env || b.test env

def denote : Program → Env → Env × Int
  | .earlyTest g inv out x y p, env =>
    if g.test env != inv then
      (env, if out.test (eval env x) (eval env y) then 1 else 0)
    else denote p env
  | .early g inv result p, env =>
    if g.test env != inv then
      (env, if result then 1 else 0)
    else denote p env
  | .split i j cmp a b yes no p, ρ =>
    denote p (if cmp.test (eval ρ a) (eval ρ b) then put ρ i (eval ρ yes) else put ρ j (eval ρ no))
  | .choose i cmp a b yes no p, ρ =>
    denote p (put ρ i (if cmp.test (eval ρ a) (eval ρ b) then eval ρ yes else eval ρ no))
  | .predicate cmp a b, ρ => (ρ, if cmp.test (eval ρ a) (eval ρ b) then 1 else 0)
  | .ret e, ρ => (ρ, eval ρ e)
  | .pair i j a b p, ρ => denote p (put (put ρ i (eval ρ a)) j (eval ρ b))
  | .assign i e p, ρ => denote p (put ρ i (eval ρ e))

def exec : Nat → List Op → Env → List Int → Option (Env × Int)
  | n+1, _ :: k, ρ, st => exec n k ρ st
  | 0, .exitValue :: _, env, [v] => some (env,v)
  | 0, .testBool c :: k, env, b :: a :: st => exec 0 k env ((if c.test a b then 1 else 0) :: st)
  | 0, .negateBool :: k, env, v :: st => exec 0 k env ((if v == 0 then 1 else 0) :: st)
  | 0, .dup :: k, env, v :: st => exec 0 k env (v :: v :: st)
  | 0, .pop :: k, env, _ :: st => exec 0 k env st
  | 0, .branchBool t n :: k, env, v :: st => exec (if (v == 1) == t then n else 0) k env st
  | 0, [.compare cmp], ρ, [b,a] => some (ρ, if cmp.test a b then 1 else 0)
  | 0, .jump n :: k, ρ, st => exec n k ρ st
  | 0, .exitCompare cmp :: _, env, [b,a] => some (env, if cmp.test a b then 1 else 0)
  | 0, .exitBool result :: _, env, [] => some (env, if result then 1 else 0)
  | 0, .branchIf cmp n :: k, env, b :: a :: st => exec (if cmp.test a b then n else 0) k env st
  | 0, .branch cmp n :: k, ρ, b :: a :: st => exec (if cmp.test a b then 0 else n) k ρ st
  | 0, [], ρ, [v] => some (ρ,v)
  | 0, .push v :: k, ρ, st => exec 0 k ρ (v :: st)
  | 0, .load i :: k, ρ, st => exec 0 k ρ (ρ i :: st)
  | 0, .swap :: k, ρ, b :: a :: st => exec 0 k ρ (a :: b :: st)
  | 0, .store i :: k, ρ, v :: st => exec 0 k (put ρ i v) st
  | 0, .neg :: k, ρ, v :: st => exec 0 k ρ (-v :: st)
  | 0, .magnitude :: k, ρ, v :: st => exec 0 k ρ ((v.natAbs : Int) :: st)
  | 0, .binary op :: k, ρ, b :: a :: st => exec 0 k ρ (op.apply a b :: st)
  | _, _, _, _ => none

inductive LabelOp where
  | mark (id : Nat)
  | instr (op : Op)
  | jump (id : Nat)
  | branch (take : Bool) (id : Nat)

namespace LabelOp

def distance (id : Nat) : List LabelOp → Option Nat
  | [] => none
  | .mark k :: tail => if id == k then some 0 else distance id tail
  | _ :: tail => (distance id tail).map Nat.succ

def decode (tail : List LabelOp) : LabelOp → Option Op
  | .branch t id => (distance id tail).map (Op.branchBool t)
  | .jump id => (distance id tail).map Op.jump
  | .instr (.branch ..) | .instr (.branchIf ..) | .instr (.branchBool ..)
  | .instr (.jump ..) | .mark _ => none
  | .instr op => some op

def resolve : List LabelOp → Option (List Op)
  | [] => some []
  | .mark id :: tail => if (distance id tail).isSome then none else resolve tail
  | op :: tail => (decode tail op).bind fun x => (resolve tail).map (List.cons x)

/-- A successful lookup skips exactly the instructions before the target.
    Labels themselves occupy no stack-machine instruction positions. -/
theorem target (id : Nat) (xs : List LabelOp) (n : Nat) (code : List Op)
    (found : distance id xs = some n) (ok : resolve xs = some code) :
    ∃ pre rest, xs = pre ++ .mark id :: rest ∧ n ≤ code.length ∧ resolve rest = some (code.drop n) := by
  induction xs generalizing n code with
  | nil => simp [distance] at found
  | cons x xs ih =>
    cases x with
    | mark k =>
      simp only [resolve] at ok
      split at ok
      · contradiction
      by_cases h : id = k
      · subst k
        simp [distance] at found
        subst n
        exact ⟨[], xs, rfl, Nat.zero_le _, ok⟩
      · obtain ⟨pre, rest, eq, bound, res⟩ := ih n code (by simpa [distance, h] using found) ok
        exact ⟨.mark k :: pre, rest, by simp [eq], bound, res⟩
    | instr op | branch t k | jump k =>
      simp only [distance, Option.map_eq_some_iff] at found
      obtain ⟨m, hm, rfl⟩ := found
      simp only [resolve, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ok
      obtain ⟨v, _, tail, ht, he⟩ := ok
      change v :: tail = code at he
      cases he
      obtain ⟨pre, rest, eq, bound, res⟩ := ih m tail hm ht
      exact ⟨_ :: pre, rest, congrArg (List.cons _) eq, Nat.succ_le_succ bound, res⟩

theorem resume (id : Nat) (xs : List LabelOp) (n : Nat) (code : List Op)
    (found : distance id xs = some n) (ok : resolve xs = some code) :
    ∃ pre rest dest, xs = pre ++ .mark id :: rest ∧ resolve rest = some dest ∧
      ∀ env st, exec n code env st = exec 0 dest env st := by
  obtain ⟨pre, rest, eq, bound, res⟩ := target id xs n code found ok
  refine ⟨pre, rest, code.drop n, eq, res, ?_⟩
  intro env st
  clear eq res found ok
  induction n generalizing code with
  | zero => rfl
  | succ n ih =>
    cases code with
    | nil => simp at bound
    | cons op tail =>
      rw [exec, List.drop_succ_cons]
      exact ih tail (Nat.le_of_succ_le_succ bound)

end LabelOp


/- A matcher frame contains the actual argument, then its own locals.
    The flattened environment puts the captured arguments after the actual. -/
namespace Frame

def index (size operand : Nat) : Option Nat :=
  if 3 ≤ operand ∧ operand ≤ size + 2 then some (size + 2 - operand) else none

def localSlot (outer j : Nat) : Nat := if j = 0 then 0 else j + outer

theorem index_correct (size operand j : Nat) :
    index size operand = some j ↔ j < size ∧ operand + j = size + 2 := by
  unfold index
  split <;> simp <;> omega

theorem index_unique (size j : Nat) (valid : j < size) :
    ∃ operand, index size operand = some j ∧
      ∀ other, index size other = some j → other = operand := by
  refine ⟨size + 2 - j, (index_correct ..).mpr (by omega), ?_⟩
  intro other h
  rw [index_correct] at h
  omega

theorem local_injective (outer i j : Nat) :
    localSlot outer i = localSlot outer j ↔ i = j := by
  unfold localSlot
  split <;> split <;> omega

theorem disjoint (outer i j : Nat) (hj : j < outer) :
    localSlot outer i ≠ j + 1 := by
  unfold localSlot
  split <;> omega

theorem store_preserves_capture (outer i j : Nat) (hj : j < outer) (env : Env) (v : Int) :
    put env (localSlot outer i) v (j + 1) = env (j + 1) := by
  simp [put, Ne.symm (disjoint outer i j hj)]

theorem store_preserves_other (outer i j : Nat) (hne : i ≠ j) (env : Env) (v : Int) :
    put env (localSlot outer i) v (localSlot outer j) = env (localSlot outer j) := by
  simp [put, local_injective, Ne.symm hne]

theorem coverage (inner outer slot : Nat) (pos : 0 < inner) :
    slot < inner + outer ↔
      (∃ i, i < inner ∧ localSlot outer i = slot) ∨ (∃ j, j < outer ∧ j + 1 = slot) := by
  constructor
  · intro h
    by_cases hz : slot = 0
    · exact Or.inl ⟨0, pos, by simp [localSlot, hz]⟩
    by_cases ho : slot ≤ outer
    · exact Or.inr ⟨slot - 1, by omega, by omega⟩
    · exact Or.inl ⟨slot - outer, by omega, by unfold localSlot; split <;> omega⟩
  · rintro (⟨i, hi, he⟩ | ⟨j, hj, he⟩)
    · unfold localSlot at he
      split at he <;> omega
    · omega

inductive Instruction where
  | readLocal (operand : Nat)
  | readOuter (operand : Nat)
  | writeLocal (operand : Nat)
  | other (op : LabelOp)

def decode (inner outer : Nat) : Instruction → Option LabelOp
  | .readLocal n => (index inner n).map fun j => .instr (.load (localSlot outer j))
  | .writeLocal n => (index inner n).map fun j => .instr (.store (localSlot outer j))
  | .readOuter n => (index outer n).map fun j => .instr (.load (j + 1))
  | .other (.instr (.load _)) | .other (.instr (.store _)) => none
  | .other op => some op

def flatten (inner outer : Nat) (code : List Instruction) : Option (List LabelOp) :=
  if inner = 0 then none else code.mapM (decode inner outer)

end Frame


namespace IntegerOp

def shift (right : Bool) (n : Int) : List Op :=
  [.push (2 ^ n.natAbs), .binary (if right != decide (n < 0) then .quot else .mul)]

def increment : List Op := [.push 1, .binary .add]

def extrema (largest : Bool) (count : Nat) : List Op :=
  List.replicate (count - 1) (.binary (if largest then .maximum else .minimum))

theorem increment_correct (env : Env) (v : Int) (st : List Int) (k : List Op) :
    exec 0 (increment ++ k) env (v :: st) = exec 0 k env ((v + 1) :: st) := by
  simp [increment, exec, Bin.apply]

theorem shift_correct (env : Env) (v n : Int) (right : Bool) (st : List Int) (k : List Op) :
    exec 0 (shift right n ++ k) env (v :: st) =
      exec 0 k env ((if right != decide (n < 0) then v >>> n.natAbs else v <<< n.natAbs) :: st) := by
  unfold shift
  split <;> simp [exec, Bin.apply, Int.shiftLeft_eq, Int.shiftRight_eq_div_pow]

theorem extrema_correct (env : Env) (v : Int) (xs st : List Int) (k : List Op) (largest : Bool) :
    exec 0 (extrema largest (xs.length + 1) ++ k) env (v :: (xs ++ st)) =
      exec 0 k env ((xs.foldl (if largest then max else min) v) :: st) := by
  induction xs generalizing v with
  | nil => simp [extrema]
  | cons x xs ih =>
    cases largest <;>
      simp [extrema, List.replicate_succ, exec, Bin.apply, Int.max_comm, Int.min_comm] at ih ⊢ <;>
      apply ih

theorem maximum_bound (xs : List Int) (v b : Int) :
    xs.foldl max v ≤ b ↔ ∀ x ∈ v :: xs, x ≤ b := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Int.max_le, List.forall_mem_cons, and_assoc]

theorem minimum_bound (xs : List Int) (v b : Int) :
    b ≤ xs.foldl min v ↔ ∀ x ∈ v :: xs, b ≤ x := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Int.le_min, List.forall_mem_cons, and_assoc]

inductive Input where
  | succ | next
  | shift (right : Bool) (count : Int)
  | extrema (count mode : Nat)
  | other (op : Frame.Instruction)

def wrap (ops : List Op) : List Frame.Instruction :=
  ops.map fun op => .other (.instr op)

def emit : Input → Option (List Frame.Instruction)
  | .succ | .next => some (wrap increment)
  | .shift right n => if n.natAbs ≤ 4096 then some (wrap (shift right n)) else none
  | .extrema count mode =>
    if 1 ≤ count ∧ count ≤ 64 ∧ (mode = 1 ∨ mode = 2)
    then some (wrap (extrema (mode == 1) count)) else none
  | .other op => some [op]

def expand (code : List Input) : Option (List Frame.Instruction) :=
  (code.mapM emit).map List.flatten

end IntegerOp


namespace YARV

structure Call where
  mid : String
  flag : Nat
  argc : Nat

inductive Ins where
  | invalid
  | mark (id : Nat)
  | getlocal_WC_0 (i : Nat) | getlocal_WC_1 (i : Nat) | setlocal_WC_0 (i : Nat)
  | putobject_INT2FIX_0_ | putobject_INT2FIX_1_ | putobject (n : Int) | boolean (b : Bool)
  | branchif (id : Nat) | branchunless (id : Nat) | jump (id : Nat)
  | nop | leave | swap | dup | pop | opt_not (c : Call)
  | opt_newarray_send (count mode : Nat)
  | opt_plus (c : Call) | opt_minus (c : Call) | opt_mult (c : Call)
  | opt_div (c : Call) | opt_mod (c : Call) | opt_and (c : Call) | opt_or (c : Call)
  | opt_lt (c : Call) | opt_le (c : Call) | opt_gt (c : Call) | opt_ge (c : Call)
  | opt_eq (c : Call) | opt_neq (eq ne : Call)
  | opt_send_without_block (c : Call) | opt_ltlt (c : Call) | opt_succ (c : Call)

inductive Token where
  | plain (op : IntegerOp.Input)
  | literal (v : Int)
  | comparison (c : Cmp)
  | shift (right : Bool)
  | boolean (b : Bool)
  | leave | nop

def primitive (op : Op) : IntegerOp.Input := .other (.other (.instr op))

def checked (c : Call) (mid : String) (argc : Nat) (t : Token) : Option Token :=
  if c.flag == 16 && c.argc == argc && c.mid == mid then some t else none

def classify : Ins → Option Token
  | .invalid => none
  | .mark id => some (.plain (.other (.other (.mark id))))
  | .getlocal_WC_0 i => some (.plain (.other (.readLocal i)))
  | .getlocal_WC_1 i => some (.plain (.other (.readOuter i)))
  | .setlocal_WC_0 i => some (.plain (.other (.writeLocal i)))
  | .putobject_INT2FIX_0_ => some (.literal 0)
  | .putobject_INT2FIX_1_ => some (.literal 1)
  | .putobject n => some (.literal n)
  | .boolean b => some (.boolean b)
  | .branchif id => some (.plain (.other (.other (.branch true id))))
  | .branchunless id => some (.plain (.other (.other (.branch false id))))
  | .jump id => some (.plain (.other (.other (.jump id))))
  | .nop => some .nop
  | .leave => some .leave
  | .swap => some (.plain (primitive .swap))
  | .opt_not c => checked c "!" 0 (.plain (primitive .negateBool))
  | .dup => some (.plain (primitive .dup))
  | .pop => some (.plain (primitive .pop))
  | .opt_newarray_send n mode => some (.plain (.extrema n mode))
  | .opt_plus c => checked c "+" 1 (.plain (primitive (.binary .add)))
  | .opt_minus c => checked c "-" 1 (.plain (primitive (.binary .sub)))
  | .opt_mult c => checked c "*" 1 (.plain (primitive (.binary .mul)))
  | .opt_div c => checked c "/" 1 (.plain (primitive (.binary .quot)))
  | .opt_mod c => checked c "%" 1 (.plain (primitive (.binary .rem)))
  | .opt_and c => checked c "&" 1 (.plain (primitive (.binary .bitAnd)))
  | .opt_or c => checked c "|" 1 (.plain (primitive (.binary .bitOr)))
  | .opt_lt c => checked c "<" 1 (.comparison .lt)
  | .opt_le c => checked c "<=" 1 (.comparison .le)
  | .opt_gt c => checked c ">" 1 (.comparison .gt)
  | .opt_ge c => checked c ">=" 1 (.comparison .ge)
  | .opt_eq c => checked c "==" 1 (.comparison .eq)
  | .opt_neq eq ne => do
    let _ ← checked eq "==" 1 (.comparison .eq)
    checked ne "!=" 1 (.comparison .ne)
  | .opt_ltlt c => checked c "<<" 1 (.shift false)
  | .opt_succ c => checked c "succ" 0 (.plain .succ)
  | .opt_send_without_block c =>
    if c.mid == ">>" then checked c ">>" 1 (.shift true)
    else if c.mid == "next" then checked c "next" 0 (.plain .next)
    else if c.mid == "abs" then checked c "abs" 0 (.plain (primitive .magnitude))
    else checked c "-@" 0 (.plain (primitive .neg))

def assemble : List Token → Option (List IntegerOp.Input)
  | [.leave] => some []
  | .nop :: tail => assemble tail
  | .plain op :: tail => (assemble tail).map (op :: ·)
  | .literal n :: .shift right :: tail => (assemble tail).map (.shift right n :: ·)
  | .literal n :: tail => (assemble tail).map (primitive (.push n) :: ·)
  | [.comparison c, .leave] => some [primitive (.compare c)]
  | .comparison c :: .leave :: tail => (assemble tail).map (primitive (.exitCompare c) :: ·)
  | .comparison c :: tail => (assemble tail).map (primitive (.testBool c) :: ·)
  | .boolean b :: .leave :: tail => (assemble tail).map (primitive (.exitBool b) :: ·)
  | _ => none

def decode (code : List Ins) := (code.mapM classify).bind assemble

theorem checked_iff (c : Call) (mid : String) (argc : Nat) (t : Token) :
    checked c mid argc t = some t ↔ c.flag = 16 ∧ c.argc = argc ∧ c.mid = mid := by
  simp [checked, and_assoc]

theorem rejects_invalid (before after : List Ins) (op : Ins) (h : classify op = none) :
    decode (before ++ op :: after) = none := by
  have fail : (before ++ op :: after).mapM classify = none := by
    induction before with
    | nil => simp [List.mapM_cons, h]
    | cons x xs ih =>
      rw [List.cons_append, List.mapM_cons, ih]
      cases classify x <;> rfl
  rw [decode, fail]
  rfl

end YARV


def SameCode (r s : List Op) : Prop :=
  ∀ (env : Env) (st : List Int), exec 0 r env st = exec 0 s env st

def plain : Op → Bool
  | .load _ | .store _ | .push _ | .binary _ | .swap | .magnitude | .neg
  | .exitCompare _ | .exitBool _ => true
  | _ => false

theorem same_step (op : Op) {r s : List Op} (ok : plain op = true) (tail : SameCode r s) :
    SameCode (op :: r) (op :: s) := by
  intro env st
  cases op <;> simp only [plain, Bool.false_eq_true] at ok
  all_goals
    match st with
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ => simp [exec, tail env] <;> apply tail

def fused (c : Cmp) (take : Bool) (n : Nat) : Op :=
  if take then .branchIf c n else .branch c n

theorem same_test (c : Cmp) (take : Bool) (m n : Nat) {r s : List Op}
    (fall : SameCode r s) (jump : ∀ e st, exec m r e st = exec n s e st) :
    SameCode (.testBool c :: .branchBool take m :: r) (fused c take n :: s) := by
  intro e st
  match st with
  | [] | [_] => cases take <;> rfl
  | b :: a :: st =>
    cases take <;> cases h : c.test a b <;> simp [exec, fused, h] <;> first | apply fall | apply jump

theorem same_dup (c : Cmp) (take : Bool) (m n : Nat) {r s : List Op}
    (fall : SameCode r s)
    (jump : ∀ e st, exec m (.pop :: r) e ((if take then 1 else 0) :: st) = exec n s e st) :
    SameCode (.testBool c :: .dup :: .branchBool take m :: .pop :: r) (fused c take n :: s) := by
  intro e st
  match st with
  | [] | [_] => cases take <;> rfl
  | b :: a :: st =>
    cases take <;> cases h : c.test a b <;> simp [exec, fused, h] <;> first | apply fall | apply jump

theorem same_jump (m n : Nat) (r s : List Op)
    (jump : ∀ e st, exec m r e st = exec n s e st) :
    SameCode (.jump m :: r) (.jump n :: s) := by
  intro e st
  rw [exec, exec, jump]

abbrev run := exec 0

theorem skip_correct (pre rest : List Op) (ρ : Env) (st : List Int) :
    exec pre.length (pre ++ rest) ρ st = exec 0 rest ρ st := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp only [List.length_cons, List.cons_append, exec, ih]

def emit : Expr → List Op → List Op
  | .lit v, k => .push v :: k
  | .read i, k => .load i :: k
  | .neg a, k => emit a (.neg :: k)
  | .magnitude a, k => emit a (.magnitude :: k)
  | .binary op a b, k => emit a (emit b (.binary op :: k))

def Guard.code : Guard → Bool → Nat → List Op
  | .atom c a b, inv, n => emit a (emit b [if inv then Op.branchIf c n else Op.branch c n])
  | .both a b, inv, n =>
    let r := b.code inv n
    a.code false (r.length + if inv then 0 else n) ++ r
  | .either a b, inv, n =>
    let r := b.code inv n
    a.code true (r.length + if inv then n else 0) ++ r

def lower : Program → List Op
  | .earlyTest g inv out x y p =>
    let t := emit x (emit y [.exitCompare out])
    g.code inv t.length ++ (t ++ lower p)
  | .early g inv result p =>
    g.code inv 1 ++ (.exitBool result :: lower p)
  | .split i j cmp a b yes no p =>
    let t := emit yes [.store i]
    let f := emit no [.store j]
    emit a (emit b (.branch cmp (t.length + 1) ::
      (t ++ (.jump f.length :: (f ++ lower p)))))
  | .choose i cmp a b yes no p =>
    let t := emit yes []
    let f := emit no []
    emit a (emit b (.branch cmp (t.length + 1) ::
      (t ++ (.jump f.length :: (f ++ (.store i :: lower p))))))
  | .predicate cmp a b => emit a (emit b [.compare cmp])
  | .ret e => emit e []
  | .pair i j a b p => emit a (emit b (.swap :: .store i :: .store j :: lower p))
  | .assign i e p => emit e (.store i :: lower p)

theorem emit_append (e : Expr) (k rest : List Op) :
    emit e k ++ rest = emit e (k ++ rest) := by
  induction e generalizing k with
  | lit | read => rfl
  | neg a ih | magnitude a ih => simp only [emit, ih, List.cons_append]
  | binary op a b ha hb => simp only [emit, ha, hb, List.cons_append]

theorem emit_correct (e : Expr) (k : List Op) (ρ : Env) (st : List Int) :
    exec 0 (emit e k) ρ st = exec 0 k ρ (eval ρ e :: st) := by
  induction e generalizing k st with
  | lit | read => rfl
  | neg a ih | magnitude a ih => simp only [emit, ih, exec, eval]
  | binary op a b ha hb => simp only [emit, ha, hb, exec, eval]

theorem skip_more (pre rest : List Op) (n : Nat) (ρ : Env) (st : List Int) :
    exec (pre.length + n) (pre ++ rest) ρ st = exec n rest ρ st := by
  induction pre with
  | nil => simp
  | cons a pre ih => simp only [List.length_cons, Nat.succ_add, List.cons_append, exec, ih]

/-- The duplicated comparison reaches the join with a known Boolean.
    On fallthrough the pop restores the incoming stack before the RHS. -/
theorem thread_guard (c : Cmp) (take join : Bool) (rhs k : List Op) (n : Nat)
    (env : Env) (a b : Int) (st : List Int) :
    exec 0 (.testBool c :: .dup :: .branchBool take (rhs.length + 1) :: .pop ::
      (rhs ++ (.branchBool join n :: k))) env (b :: a :: st) =
    if c.test a b == take then exec (if take == join then n else 0) k env st
    else exec 0 (rhs ++ (.branchBool join n :: k)) env st := by
  rw [exec, exec, exec]
  cases h : c.test a b <;> cases take <;> cases join <;> simp [exec, skip_correct]

theorem Guard.correct (g : Guard) (inv : Bool) (n : Nat) (k : List Op) (ρ : Env) (st : List Int) :
    exec 0 (g.code inv n ++ k) ρ st = exec (if g.test ρ == inv then n else 0) k ρ st := by
  induction g generalizing inv n k with
  | atom c a b =>
    rw [code, emit_append, emit_append, List.cons_append, List.nil_append, emit_correct, emit_correct]
    cases inv <;> cases h : c.test (eval ρ a) (eval ρ b) <;> simp [test, exec, h]
  | both a b ha hb | either a b ha hb =>
    simp only [code, List.append_assoc, ha]
    cases inv <;> cases h : a.test ρ <;>
      simp [test, h, skip_more, skip_correct, hb]

theorem preserves (p : Program) (ρ : Env) :
    exec 0 (lower p) ρ [] = some (denote p ρ) := by
  induction p generalizing ρ with
  | split i j cmp a b yes no p ih =>
    rw [lower, emit_correct, emit_correct, denote, exec]
    cases h : cmp.test (eval ρ a) (eval ρ b) with
    | true =>
      simp only [ite_true]
      rw [emit_append yes, List.cons_append, List.nil_append, emit_correct, exec, exec, skip_correct, ih]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have skip := skip_correct (emit yes [.store i] ++ [.jump (emit no [.store j]).length])
        (emit no [.store j] ++ lower p) ρ []
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
        List.cons_append, List.nil_append] at skip
      rw [skip, emit_append, List.cons_append, List.nil_append, emit_correct, exec, ih]
  | choose i cmp a b yes no p ih =>
    rw [lower, emit_correct, emit_correct, denote]
    rw [exec]
    cases h : cmp.test (eval ρ a) (eval ρ b) with
    | true =>
      simp only [ite_true]
      rw [emit_append yes, List.nil_append]
      rw [emit_correct, exec, skip_correct, exec, ih]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have skip := skip_correct (emit yes [] ++ [.jump (emit no []).length])
        (emit no [] ++ (.store i :: lower p)) ρ []
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
        List.cons_append, List.nil_append] at skip
      rw [skip, emit_append, List.nil_append, emit_correct, exec, ih]
  | earlyTest g inv out x y p ih =>
    rw [lower, Guard.correct, denote]
    cases inv <;> cases h : g.test ρ <;>
      simp [skip_correct, ih]
    all_goals first
      | rw [skip_correct, ih]
      | rw [emit_append, emit_append, emit_correct, emit_correct, List.cons_append, exec]
  | early g inv result p ih =>
    rw [lower, Guard.correct, denote]
    cases inv <;> cases h : g.test ρ <;> simp [exec, ih]
  | predicate cmp a b => rw [lower, emit_correct, emit_correct]; rfl
  | ret e => rw [lower, emit_correct]; rfl
  | pair i j a b p ih => rw [lower, emit_correct, emit_correct, exec, exec, exec, ih, denote]
  | assign i e p ih => rw [lower, emit_correct, exec, ih, denote]

/-- Terminal predicates and early Boolean exits use the VM's 0/1 representation of Bool. -/
def predicateResult : Program → Bool
  | .earlyTest _ _ _ _ _ p => predicateResult p
  | .early _ _ _ p => predicateResult p
  | .predicate .. => true
  | .ret .. => false
  | .assign _ _ p | .pair _ _ _ _ p | .choose _ _ _ _ _ _ p | .split _ _ _ _ _ _ _ p =>
    predicateResult p

theorem boolean_result (p : Program) (h : predicateResult p = true) (s : Env) :
    ∃ b : Bool, (denote p s).2 = (if b then 1 else 0) ∧
      exec 0 (lower p) s [] = some ((denote p s).1, if b then 1 else 0) := by
  rw [preserves]
  induction p generalizing s with
  | ret => contradiction
  | earlyTest g inv out x y p ih =>
    rw [denote]
    split
    . exact Exists.intro (out.test (eval s x) (eval s y)) (And.intro rfl rfl)
    . exact ih h _
  | early g inv result p ih =>
    rw [denote]
    split
    . exact Exists.intro result (And.intro rfl rfl)
    . exact ih h _
  | predicate cmp a b => exact ⟨cmp.test (eval s a) (eval s b), rfl, rfl⟩
  | assign _ _ _ ih | pair _ _ _ _ _ ih | choose _ _ _ _ _ _ _ ih | split _ _ _ _ _ _ _ _ ih =>
    rw [denote]
    exact ih h _

/-- Decode a single expression without trusting the Ruby-side normalization. -/
def YARV.lower (inner outer : Nat) (code : List YARV.Ins) : Option (List Op) :=
  (((YARV.decode code).bind IntegerOp.expand).bind (Frame.flatten inner outer)).bind LabelOp.resolve

theorem direct_correct (inner outer : Nat) (code : List YARV.Ins) (p : Program)
    (h : YARV.lower inner outer code = some (lower p)) (env : Env) :
    (YARV.lower inner outer code).bind (fun ops => exec 0 ops env []) = some (denote p env) := by
  rw [h, Option.bind_some, preserves]

namespace Decision

inductive Tree where
  | value (e : Expr)
  | boolean (b : Bool)
  | comparison (c : Cmp) (a b : Expr)
  | branch (c : Cmp) (a b : Expr) (yes no : Tree)

abbrev Result := Sum Int (Sum Bool (List Nat))

def denote (env : Env) : Tree → Result
  | .value e => .inl (eval env e)
  | .boolean b => .inr (.inl b)
  | .comparison c a b =>
    if c.test (eval env a) (eval env b) then .inr (.inl true) else .inr (.inl false)
  | .branch c a b yes no =>
    if c.test (eval env a) (eval env b) then denote env yes else denote env no

def finish (env : Env) : Result → Option (Env × Int)
  | .inl n => some (env,n)
  | .inr (.inl b) => some (env,if b then 1 else 0)
  | .inr (.inr _) => none

def lower : Tree → List Op
  | .value e => emit e [.exitValue]
  | .boolean b => [.exitBool b]
  | .comparison c a b => emit a (emit b [.exitCompare c])
  | .branch c a b yes no =>
    emit a (emit b (.testBool c :: .branchBool false (lower yes).length :: (lower yes ++ lower no)))

theorem correct (t : Tree) (env : Env) (suffix : List Op) :
    exec 0 (lower t ++ suffix) env [] = finish env (denote env t) := by
  induction t generalizing suffix with
  | value e => rw [lower, emit_append, emit_correct, List.cons_append, exec]; rfl
  | boolean b => rfl
  | comparison c a b =>
    rw [lower, emit_append, emit_append, emit_correct, emit_correct, List.cons_append, exec, denote]
    cases c.test (eval env a) (eval env b) <;> rfl
  | branch c a b yes no hy hn =>
    rw [lower, emit_append, emit_append, emit_correct, emit_correct, List.cons_append,
      List.cons_append, List.append_assoc, exec, exec, denote]
    cases h : c.test (eval env a) (eval env b) <;> simp [skip_correct, hy, hn]

theorem total (t : Tree) (env : Env) :
    ∃ v, finish env (denote env t) = some (env,v) := by
  induction t with
  | value e => exact ⟨eval env e, rfl⟩
  | boolean b => exact ⟨if b then 1 else 0, rfl⟩
  | comparison c a b =>
    rw [denote]
    split
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  | branch c a b yes no hy hn =>
    rw [denote]
    split
    · exact hy
    · exact hn

open YARV

def assemble : List Token → Option (List IntegerOp.Input)
  | [] => some []
  | .leave :: tail => (assemble tail).map (primitive .exitValue :: ·)
  | .nop :: tail => assemble tail
  | .plain op :: tail => (assemble tail).map (op :: ·)
  | .literal n :: .shift right :: tail => (assemble tail).map (.shift right n :: ·)
  | .literal n :: tail => (assemble tail).map (primitive (.push n) :: ·)
  | .comparison c :: .leave :: tail => (assemble tail).map (primitive (.exitCompare c) :: ·)
  | .comparison c :: tail => (assemble tail).map (primitive (.testBool c) :: ·)
  | .boolean b :: .leave :: tail => (assemble tail).map (primitive (.exitBool b) :: ·)
  | _ => none

def decode (inner outer : Nat) (code : List Ins) : Option (List Op) :=
  ((((code.mapM classify).bind assemble).bind IntegerOp.expand).bind
    (Frame.flatten inner outer)).bind LabelOp.resolve

/- The same suffix can be reached by multiple paths in the source tree. -/
def advance (n : Nat) (code : List Op) : Option (List Op) :=
  if n ≤ code.length then some (code.drop n) else none

theorem advance_correct {n : Nat} {code dest : List Op} (h : advance n code = some dest)
    (env : Env) (st : List Int) : exec n code env st = exec 0 dest env st := by
  unfold advance at h
  split at h
  · rename_i bound
    cases h
    induction n generalizing code with
    | zero => rfl
    | succ n ih =>
      cases code with
      | nil => simp at bound
      | cons op tail =>
        rw [exec, List.drop_succ_cons]
        exact ih (Nat.le_of_succ_le_succ bound)
  · contradiction

def edge (b : Bool) : List Op → Option (List Op)
  | .branchBool t n :: tail => advance (if b == t then n else 0) tail
  | _ => none

theorem edge_correct {code dest : List Op} {b : Bool} (h : edge b code = some dest)
    (env : Env) : exec 0 code env [if b then 1 else 0] = exec 0 dest env [] := by
  unfold edge at h
  split at h
  · rw [exec]
    cases b <;> exact advance_correct h env []
  · contradiction

def joined (b : Bool) : List Op → Option (List Op)
  | .exitValue :: _ => some [.exitBool b]
  | code => edge b code

theorem joined_correct {code dest : List Op} {b : Bool} (h : joined b code = some dest)
    (env : Env) : exec 0 code env [if b then 1 else 0] = exec 0 dest env [] := by
  unfold joined at h
  split at h
  · cases h; rfl
  · exact edge_correct h env

def walk : Nat → Bool → List Op → Option (List Op)
  | k+1, b, code => match code with
    | .negateBool :: tail => walk k (!b) tail
    | .dup :: .branchBool t n :: .pop :: tail =>
      if b == t then (advance n (.pop :: tail)).bind (walk k b) else some tail
    | other => joined b other
  | 0, b, code => joined b code

theorem walk_correct {fuel : Nat} {code dest : List Op} {b : Bool} (h : walk fuel b code = some dest)
    (env : Env) : exec 0 code env [if b then 1 else 0] = exec 0 dest env [] := by
  induction fuel generalizing code b with
  | zero => exact joined_correct h env
  | succ k ih =>
    simp only [walk] at h
    split at h
    · rw [exec]
      cases b <;> exact ih h
    · rw [exec, exec]
      have hb : (((if b then 1 else 0 : Int) == 1)) = b := by cases b <;> rfl
      rw [hb]
      split at h
      · rename_i hit
        rw [ite_eq_left hit]
        obtain ⟨rest, ha, he⟩ := Option.bind_eq_some_iff.mp h
        rw [advance_correct ha, ih he]
      · rename_i miss
        rw [ite_eq_right miss, exec]
        cases h
        rfl
    · exact joined_correct h env

def follow (b : Bool) (code : List Op) := walk code.length b code

theorem follow_correct {code dest : List Op} {b : Bool} (h : follow b code = some dest)
    (env : Env) : exec 0 code env [if b then 1 else 0] = exec 0 dest env [] :=
  walk_correct h env

def check : Tree → List Op → Bool
  | .branch c a b yes no, code =>
    let pre := emit a (emit b [.testBool c])
    let rest := code.drop pre.length
    decide (code.take pre.length = pre) &&
      match follow true rest, follow false rest with
      | some y, some n => check yes y && check no n
      | _, _ => false
  | t, code => decide (code.take (lower t).length = lower t)

theorem prefix_correct (t : Tree) (code : List Op) (env : Env)
    (h : code.take (lower t).length = lower t) :
    exec 0 code env [] = finish env (denote env t) := by
  have eq := List.take_append_drop (lower t).length code
  rw [h] at eq
  rw [← eq, correct]

theorem check_correct (t : Tree) (code : List Op) (h : check t code = true) (env : Env) :
    exec 0 code env [] = finish env (denote env t) := by
  induction t generalizing code with
  | branch c a b yes no hy hn =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, paths⟩ := h
    split at paths
    · rename_i y n ey en
      rw [Bool.and_eq_true] at paths
      have eq := List.take_append_drop (emit a (emit b [.testBool c])).length code
      rw [hp] at eq
      rw [← eq, emit_append, emit_append, emit_correct, emit_correct, List.cons_append,
        List.nil_append, exec, denote]
      cases c.test (eval env a) (eval env b) with
      | true => rw [follow_correct ey, hy y paths.1]; rfl
      | false => rw [follow_correct en, hn n paths.2]; rfl
    · contradiction
  | value e | boolean v | comparison c a b =>
    simp only [check, decide_eq_true_eq] at h
    exact prefix_correct _ code env h


theorem run_checked {t : Tree} {code : Option (List Op)}
    (h : code.map (check t) = some true) (env : Env) :
    code.bind (fun ops => exec 0 ops env []) = finish env (denote env t) := by
  obtain ⟨ops, rfl, ok⟩ := Option.map_eq_some_iff.mp h
  exact check_correct t ops ok env

end Decision


end GenLocals
