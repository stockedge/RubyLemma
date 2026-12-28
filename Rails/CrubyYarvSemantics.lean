/-!
# Phase 2 (`#186`, `#188`, `#189`, `#190`): CRuby YARV Formal Semantics,
# Sound Partial Evaluation, and Low-Level <-> High-Level Refinement

This module formalizes a concrete subset of the real CRuby YARV bytecode
instruction set extracted directly from `RubyVM::InstructionSequence.compile`
(pinned CRuby 4.0.10, JIT disabled) by `lib/rails_formal/cruby_yarv_importer.rb`.

Kernel-checked theorems (standard axioms `[propext, Classical.choice, Quot.sound]` only):
1. `specializeYarv_sound`: specializing `getlocal` instructions against static
   bindings preserves exact YARV execution for ALL programs (that do not overwrite
   static locals), ALL fuel bounds, and ALL dynamic environments.
2. `deadBranchUnless_true_step` / `deadBranchUnless_false_step`: sound branch
   pruning when the branch condition is statically known.
3. `compileHighExpr_refines_evalHighExpr`: universal simulation/refinement
   connecting the low-level CRuby YARV VM to the high-level Ruby expression IR
   (`HighExpr`) for ALL expressions and ALL environments.
-/

namespace Rails.CrubyYarvSemantics

inductive YarvVal where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | arr (xs : List YarvVal)
  | nilVal
  deriving Repr, Inhabited

mutual
  def yarvValBeq : YarvVal → YarvVal → Bool
    | .int a, .int b => decide (a = b)
    | .bool a, .bool b => a == b
    | .str a, .str b => a == b
    | .arr xs, .arr ys => yarvValListBeq xs ys
    | .nilVal, .nilVal => true
    | _, _ => false

  def yarvValListBeq : List YarvVal → List YarvVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => yarvValBeq x y && yarvValListBeq xs ys
    | _, _ => false
end

instance : BEq YarvVal := ⟨yarvValBeq⟩

@[simp] theorem yarvVal_int_beq (a b : Int) :
    (YarvVal.int a == YarvVal.int b) = decide (a = b) := rfl

@[simp] theorem yarvVal_bool_beq (a b : Bool) :
    (YarvVal.bool a == YarvVal.bool b) = (a == b) := rfl

@[simp] theorem yarvVal_str_beq (a b : String) :
    (YarvVal.str a == YarvVal.str b) = (a == b) := rfl

@[simp] theorem yarvVal_nilVal_beq :
    (YarvVal.nilVal == YarvVal.nilVal) = true := rfl

inductive ArrayTest where
  | anyTrue | allTrue | noneTrue | oneTrue
  deriving BEq, Repr, Inhabited

inductive ArrayCmp where
  | lt | le | gt | ge | eq | neq
  deriving BEq, Repr, Inhabited

def ArrayCmp.apply (cmp : ArrayCmp) (bound value : YarvVal) : Option YarvVal :=
  match value, bound with
  | .int x, .int y => some (.bool (match cmp with
    | .lt => decide (x < y)
    | .le => decide (x ≤ y)
    | .gt => decide (x > y)
    | .ge => decide (x ≥ y)
    | .eq => decide (x = y)
    | .neq => decide (x ≠ y)))
  | _, _ => none

inductive ArrayOp where
  | plus | minus | mult
  deriving BEq, Repr, Inhabited

inductive ArrayBound where
  | element
  | bin (op : ArrayOp) (lhs rhs : ArrayBound)
  | localSlot (idx : Nat)
  | literal (n : Int)
  deriving BEq, Repr, Inhabited

def ArrayBound.read (bound : ArrayBound) (env : Nat → YarvVal) (item : YarvVal) : YarvVal :=
  match bound with
  | .element => item
  | .bin op lhs rhs =>
    match lhs.read env item, rhs.read env item with
    | .int x, .int y => .int (match op with
      | .plus => x + y
      | .minus => x - y
      | .mult => x * y)
    | _, _ => .nilVal
  | .localSlot idx => env idx
  | .literal n => .int n

def ArrayCmp.test (cmp : ArrayCmp) (lhs rhs : ArrayBound)
    (env : Nat → YarvVal) (item : YarvVal) : Option YarvVal :=
  cmp.apply (rhs.read env item) (lhs.read env item)

inductive YarvInstr where
  | raiseLiteral (message : List Nat)
  | putobject (v : YarvVal)
  | getlocal (idx : Nat)
  | setlocal (idx : Nat)
  | opt_plus
  | opt_minus
  | opt_mult
  | opt_div
  | opt_mod
  | opt_lt
  | opt_le
  | opt_gt
  | opt_ge
  | opt_eq
  | opt_neq
  | opt_not
  | newarray (n : Nat)
  | opt_length
  | opt_empty_p
  | arrayInclude (count : Nat)
  | arrayMember
  | arrayTest (kind : ArrayTest)
  | arrayCompare (kind : ArrayTest) (cmp : ArrayCmp) (lhs rhs : ArrayBound)
  | literalInclude (values : List YarvVal)
  | opt_aref
  | branchunless (target : Nat)
  | branchif (target : Nat)
  | jump (target : Nat)
  | dup | pop
  | leave
  deriving BEq, Repr, Inhabited

inductive YarvOutcome where
  | returned (v : YarvVal)
  | raised (exc : String)
  | typeError (msg : String)
  | outOfFuel
  | invalidPc
  deriving BEq, Repr, Inhabited

def isTruthy : YarvVal → Bool
  | .nilVal => false
  | .bool false => false
  | _ => true

def ArrayTest.eval (kind : ArrayTest) (xs : List YarvVal) : Bool :=
  match kind with
  | .anyTrue => xs.any isTruthy
  | .allTrue => xs.all isTruthy
  | .noneTrue => !(xs.any isTruthy)
  | .oneTrue => decide (xs.countP isTruthy = 1)

def ArrayTest.advance (kind : ArrayTest) (hit : Bool) : Sum Bool ArrayTest :=
  match kind, hit with
  | .anyTrue, true => .inl true
  | .allTrue, false | .noneTrue, true => .inl false
  | .oneTrue, true => .inr .noneTrue
  | _, _ => .inr kind

-- Count the failing call too. A decisive result never evaluates the tail.
def ArrayTest.scan (kind : ArrayTest) (f : YarvVal → Option YarvVal) :
    List YarvVal → Option Bool × Nat
  | [] => (some (kind.eval []), 0)
  | x :: xs =>
    match f x with
    | none => (none, 1)
    | some y =>
      match kind.advance (isTruthy y) with
      | .inl b => (some b, 1)
      | .inr k =>
        let r := k.scan f xs
        (r.1, r.2 + 1)

private theorem count_zero_any (xs : List YarvVal) :
    decide (xs.countP isTruthy = 0) = !(xs.any isTruthy) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : isTruthy x <;> simp [List.any, h] at ih ⊢
    exact ih

theorem ArrayTest.eval_cons (kind : ArrayTest) (y : YarvVal) (ys : List YarvVal) :
    kind.eval (y :: ys) = (match kind.advance (isTruthy y) with
      | .inl b => b
      | .inr k => k.eval ys) := by
  cases kind <;> cases h : isTruthy y <;>
    simp [ArrayTest.advance, ArrayTest.eval, h, List.any, List.all]
  simpa using count_zero_any ys

theorem ArrayTest.scan_agrees (kind : ArrayTest) (f : YarvVal → Option YarvVal)
    (xs ys : List YarvVal) (h : xs.mapM f = some ys) :
    (kind.scan f xs).1 = some (kind.eval ys) := by
  induction xs generalizing kind ys with
  | nil =>
    simp at h
    subst ys
    rfl
  | cons x xs ih =>
    cases hx : f x <;> cases ht : xs.mapM f <;> simp [List.mapM_cons, hx, ht] at h
    subst ys
    rw [ArrayTest.scan, hx, ArrayTest.eval_cons]
    simp only
    split <;> simp [ih _ _ ht]

theorem ArrayTest.scan_bound (kind : ArrayTest) (f : YarvVal → Option YarvVal)
    (xs : List YarvVal) : (kind.scan f xs).2 ≤ xs.length := by
  induction xs generalizing kind with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [ArrayTest.scan, List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · split
      · exact Nat.succ_le_succ (Nat.zero_le _)
      · exact Nat.succ_le_succ (ih _)

-- Once evaluation has stopped inside a prefix, no extension can change
-- the outcome or the number of block invocations, even if it would fail.
theorem ArrayTest.scan_stopped (kind : ArrayTest) (f : YarvVal → Option YarvVal)
    (xs tail : List YarvVal) (h : (kind.scan f xs).2 < xs.length) :
    kind.scan f (xs ++ tail) = kind.scan f xs := by
  induction xs generalizing kind with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.cons_append, ArrayTest.scan, ArrayTest.scan]
    rw [ArrayTest.scan, List.length_cons] at h
    cases hx : f x with
    | none => simp
    | some y =>
      cases ha : kind.advance (isTruthy y) with
      | inl b => simp [ha]
      | inr k =>
        simp [hx, ha] at h
        simp [ha, ih k h]

def updateLocal (locals : Nat → YarvVal) (idx : Nat) (v : YarvVal) : Nat → YarvVal :=
  fun i => if i == idx then v else locals i

def evalYarvStep (instr : YarvInstr) (pc : Nat) (stack : List YarvVal)
    (locals : Nat → YarvVal) : Sum YarvOutcome (Nat × List YarvVal × (Nat → YarvVal)) :=
  match instr with
  | .raiseLiteral _ => .inl (.raised "RuntimeError")
  | .putobject v => .inr (pc + 1, v :: stack, locals)
  | .getlocal idx => .inr (pc + 1, locals idx :: stack, locals)
  | .setlocal idx =>
    match stack with
    | v :: rest => .inr (pc + 1, rest, updateLocal locals idx v)
    | [] => .inl (.typeError "stack_underflow_setlocal")
  | .opt_plus =>
    match stack with
    | .int b :: .int a :: rest => .inr (pc + 1, .int (a + b) :: rest, locals)
    | .str b :: .str a :: rest => .inr (pc + 1, .str (a ++ b) :: rest, locals)
    | _ => .inl (.typeError "opt_plus_type_error")
  | .opt_minus =>
    match stack with
    | .int b :: .int a :: rest => .inr (pc + 1, .int (a - b) :: rest, locals)
    | _ => .inl (.typeError "opt_minus_type_error")
  | .opt_mult =>
    match stack with
    | .int b :: .int a :: rest => .inr (pc + 1, .int (a * b) :: rest, locals)
    | _ => .inl (.typeError "opt_mult_type_error")
  | .opt_div =>
    match stack with
    | .int b :: .int a :: rest =>
      if b == 0 then .inl (.raised "ZeroDivisionError")
      else .inr (pc + 1, .int (Int.fdiv a b) :: rest, locals)
    | _ => .inl (.typeError "opt_div_type_error")
  | .opt_mod =>
    match stack with
    | .int b :: .int a :: rest =>
      if b == 0 then .inl (.raised "ZeroDivisionError")
      else .inr (pc + 1, .int (Int.fmod a b) :: rest, locals)
    | _ => .inl (.typeError "opt_mod_type_error")
  | .newarray n =>
    if stack.length < n then
      .inl (.typeError "newarray_underflow")
    else
      let elems := (stack.take n).reverse
      let rest := stack.drop n
      .inr (pc + 1, .arr elems :: rest, locals)
  | .arrayCompare kind cmp lhs rhs =>
    match stack with
    | .arr xs :: rest =>
      match (kind.scan (cmp.test lhs rhs locals) xs).1 with
      | some b => .inr (pc+1, .bool b :: rest, locals)
      | none => .inl (.typeError "array_comparison")
    | _ => .inl (.typeError "array_test_receiver")
  | .arrayTest kind =>
    match stack with
    | .arr xs :: rest => .inr (pc+1, .bool (kind.eval xs) :: rest, locals)
    | _ => .inl (.typeError "array_test_receiver")
  | .arrayMember =>
    match stack with
    | needle :: .arr xs :: rest => .inr (pc+1, .bool (xs.any (fun x => x == needle)) :: rest, locals)
    | _ => .inl (.typeError "array_include_receiver")
  | .arrayInclude count =>
    match stack with
    | needle :: args =>
      if count ≤ args.length then
        .inr (pc + 1, .bool ((args.take count).reverse.any (fun x => x == needle)) :: args.drop count, locals)
      else .inl (.typeError "array_include_underflow")
    | [] => .inl (.typeError "array_include_underflow")
  | .literalInclude values =>
    match stack with
    | needle :: rest => .inr (pc + 1, .bool (values.any (fun x => x == needle)) :: rest, locals)
    | [] => .inl (.typeError "literal_include_underflow")
  | .opt_empty_p =>
    match stack with
    | .arr xs :: rest => .inr (pc + 1, .bool xs.isEmpty :: rest, locals)
    | .str s :: rest => .inr (pc + 1, .bool s.isEmpty :: rest, locals)
    | _ => .inl (.typeError "opt_empty_p_type_error")
  | .opt_length =>
    match stack with
    | .str s :: rest => .inr (pc + 1, .int (Int.ofNat s.length) :: rest, locals)
    | .arr xs :: rest => .inr (pc + 1, .int (Int.ofNat xs.length) :: rest, locals)
    | _ => .inl (.typeError "opt_length_type_error")
  | .opt_aref =>
    match stack with
    | .int i :: .arr xs :: rest =>
      if i < 0 then
        let pos : Int := Int.ofNat xs.length + i
        if pos < 0 then .inr (pc + 1, .nilVal :: rest, locals)
        else .inr (pc + 1, (xs[pos.toNat]?.getD .nilVal) :: rest, locals)
      else
        .inr (pc + 1, (xs[i.toNat]?.getD .nilVal) :: rest, locals)
    | _ => .inl (.typeError "opt_aref_type_error")
  | .opt_lt =>
    match stack with
    | .int b :: .int a :: rest => .inr (pc + 1, .bool (decide (a < b)) :: rest, locals)
    | _ => .inl (.typeError "opt_lt_type_error")
  | .opt_le =>
    match stack with
    | .int b :: .int a :: rest => .inr (pc + 1, .bool (decide (a ≤ b)) :: rest, locals)
    | _ => .inl (.typeError "opt_le_type_error")
  | .opt_gt =>
    match stack with
    | .int b :: .int a :: rest => .inr (pc + 1, .bool (decide (b < a)) :: rest, locals)
    | _ => .inl (.typeError "opt_gt_type_error")
  | .opt_ge =>
    match stack with
    | .int b :: .int a :: rest => .inr (pc + 1, .bool (decide (b ≤ a)) :: rest, locals)
    | _ => .inl (.typeError "opt_ge_type_error")
  | .opt_eq =>
    match stack with
    | b :: a :: rest => .inr (pc + 1, .bool (a == b) :: rest, locals)
    | _ => .inl (.typeError "opt_eq_underflow")
  | .opt_neq =>
    match stack with
    | b :: a :: rest => .inr (pc + 1, .bool (a != b) :: rest, locals)
    | _ => .inl (.typeError "opt_neq_underflow")
  | .opt_not =>
    match stack with
    | a :: rest => .inr (pc + 1, .bool (!isTruthy a) :: rest, locals)
    | _ => .inl (.typeError "opt_not_underflow")
  | .branchunless target =>
    match stack with
    | v :: rest =>
      if isTruthy v then .inr (pc + 1, rest, locals) else .inr (target, rest, locals)
    | [] => .inl (.typeError "branchunless_underflow")
  | .branchif target =>
    match stack with
    | v :: rest =>
      if isTruthy v then .inr (target, rest, locals) else .inr (pc + 1, rest, locals)
    | [] => .inl (.typeError "branchif_underflow")
  | .jump target => .inr (target, stack, locals)
  | .dup =>
    match stack with
    | v :: rest => .inr (pc + 1, v :: v :: rest, locals)
    | [] => .inl (.typeError "dup_underflow")
  | .pop =>
    match stack with
    | _ :: rest => .inr (pc + 1, rest, locals)
    | [] => .inl (.typeError "pop_underflow")
  | .leave =>
    match stack with
    | v :: _ => .inl (.returned v)
    | [] => .inl (.typeError "leave_empty_stack")

def evalYarvLoop : Nat → List YarvInstr → Nat → List YarvVal → (Nat → YarvVal) → YarvOutcome
  | 0, _, _, _, _ => .outOfFuel
  | fuel + 1, prog, pc, stack, locals =>
    match prog[pc]? with
    | none => .invalidPc
    | some instr =>
      match evalYarvStep instr pc stack locals with
      | .inl outcome => outcome
      | .inr (pc', stack', locals') => evalYarvLoop fuel prog pc' stack' locals'

def evalYarv (fuel : Nat) (prog : List YarvInstr) (locals : Nat → YarvVal) : YarvOutcome :=
  evalYarvLoop fuel prog 0 [] locals

/-! ## Sound Partial Evaluation (`#189`) -/

def specializeInstr (staticLocals : Nat → Option YarvVal) : YarvInstr → YarvInstr
  | .getlocal idx =>
    match staticLocals idx with
    | some v => .putobject v
    | none => .getlocal idx
  | instr => instr

def specializeYarv (prog : List YarvInstr) (staticLocals : Nat → Option YarvVal) : List YarvInstr :=
  prog.map (specializeInstr staticLocals)

def instrNoStaticWrite (staticLocals : Nat → Option YarvVal) : YarvInstr → Prop
  | .setlocal idx => staticLocals idx = none
  | _ => True

def progNoStaticWrites (prog : List YarvInstr) (staticLocals : Nat → Option YarvVal) : Prop :=
  ∀ instr ∈ prog, instrNoStaticWrite staticLocals instr

def envAgrees (staticLocals : Nat → Option YarvVal) (dynLocals : Nat → YarvVal) : Prop :=
  ∀ i v, staticLocals i = some v → dynLocals i = v

theorem specializeInstr_step_eq (staticLocals : Nat → Option YarvVal)
    (dynLocals : Nat → YarvVal) (instr : YarvInstr) (pc : Nat) (stack : List YarvVal)
    (hagree : envAgrees staticLocals dynLocals) :
    evalYarvStep (specializeInstr staticLocals instr) pc stack dynLocals =
      evalYarvStep instr pc stack dynLocals := by
  cases instr with
  | getlocal idx =>
    simp only [specializeInstr]
    cases hs : staticLocals idx with
    | none => rfl
    | some v =>
      have hv : dynLocals idx = v := hagree idx v hs
      simp [evalYarvStep, hv]
  | _ => rfl

theorem evalYarvStep_locals_eq_of_ne_setlocal (instr : YarvInstr) (pc pc' : Nat)
    (stack stack' : List YarvVal) (locals locals' : Nat → YarvVal)
    (hne : ∀ idx, instr ≠ .setlocal idx)
    (hstep : evalYarvStep instr pc stack locals = .inr (pc', stack', locals')) :
    locals' = locals := by
  cases instr with
  | raiseLiteral _ => simp [evalYarvStep] at hstep
  | setlocal idx => exact absurd rfl (hne idx)
  | putobject _ | getlocal _ | jump _ =>
    simp [evalYarvStep] at hstep
    exact hstep.2.2.symm
  | leave =>
    cases stack <;> simp [evalYarvStep] at hstep
  | opt_plus =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons b rest1 =>
      cases b with
      | int _ =>
        cases rest1 with
        | nil => simp [evalYarvStep] at hstep
        | cons a rest2 =>
          cases a <;> simp [evalYarvStep] at hstep
          exact hstep.2.2.symm
      | str _ =>
        cases rest1 with
        | nil => simp [evalYarvStep] at hstep
        | cons a rest2 =>
          cases a <;> simp [evalYarvStep] at hstep
          exact hstep.2.2.symm
      | bool _ | arr _ | nilVal => simp [evalYarvStep] at hstep
  | opt_div | opt_mod =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons b rest1 =>
      cases b with
      | int bv =>
        cases rest1 with
        | nil => simp [evalYarvStep] at hstep
        | cons a rest2 =>
          cases a with
          | int _ =>
            simp only [evalYarvStep] at hstep
            split at hstep <;> simp at hstep
            exact hstep.2.2.symm
          | bool _ | str _ | arr _ | nilVal => simp [evalYarvStep] at hstep
      | bool _ | str _ | arr _ | nilVal => simp [evalYarvStep] at hstep
  | opt_minus | opt_mult | opt_lt | opt_le | opt_gt | opt_ge =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons b rest1 =>
      cases b with
      | int _ =>
        cases rest1 with
        | nil => simp [evalYarvStep] at hstep
        | cons a rest2 =>
          cases a <;> simp [evalYarvStep] at hstep
          exact hstep.2.2.symm
      | bool _ | str _ | arr _ | nilVal => simp [evalYarvStep] at hstep
  | newarray n =>
    simp only [evalYarvStep] at hstep
    split at hstep <;> simp at hstep
    exact hstep.2.2.symm
  | arrayMember =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons needle args =>
      cases args with
      | nil => simp [evalYarvStep] at hstep
      | cons a rest =>
        cases a <;> simp [evalYarvStep] at hstep
        exact hstep.2.2.symm
  | arrayInclude n =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons needle args =>
      simp only [evalYarvStep] at hstep
      split at hstep <;> simp at hstep
      exact hstep.2.2.symm
  | literalInclude xs =>
    cases stack <;> simp [evalYarvStep] at hstep
    exact hstep.2.2.symm
  | arrayCompare kind cmp lhs rhs =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons a rest =>
      cases a <;> simp [evalYarvStep] at hstep
      split at hstep <;> simp at hstep
      exact hstep.2.2.symm
  | opt_length | opt_empty_p | arrayTest _ =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons a rest =>
      cases a <;> simp [evalYarvStep] at hstep
      all_goals exact hstep.2.2.symm
  | opt_aref =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons i rest1 =>
      cases i with
      | int _ =>
        cases rest1 with
        | nil => simp [evalYarvStep] at hstep
        | cons a rest2 =>
          cases a with
          | arr _ =>
            simp only [evalYarvStep] at hstep
            split at hstep
            · split at hstep <;> simp at hstep <;> exact hstep.2.2.symm
            · simp at hstep; exact hstep.2.2.symm
          | int _ | bool _ | str _ | nilVal => simp [evalYarvStep] at hstep
      | bool _ | str _ | arr _ | nilVal => simp [evalYarvStep] at hstep
  | opt_eq | opt_neq =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons b rest1 =>
      cases rest1 with
      | nil => simp [evalYarvStep] at hstep
      | cons a rest2 =>
        simp [evalYarvStep] at hstep
        exact hstep.2.2.symm
  | opt_not | dup | pop =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons a rest =>
      simp [evalYarvStep] at hstep
      exact hstep.2.2.symm
  | branchunless _ | branchif _ =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons v rest =>
      simp only [evalYarvStep] at hstep
      split at hstep <;> simp at hstep <;> exact hstep.2.2.symm

theorem evalYarvStep_preserves_envAgrees (staticLocals : Nat → Option YarvVal)
    (dynLocals dynLocals' : Nat → YarvVal) (instr : YarvInstr)
    (pc pc' : Nat) (stack stack' : List YarvVal)
    (hagree : envAgrees staticLocals dynLocals)
    (hnowrite : instrNoStaticWrite staticLocals instr)
    (hstep : evalYarvStep instr pc stack dynLocals = .inr (pc', stack', dynLocals')) :
    envAgrees staticLocals dynLocals' := by
  cases instr with
  | raiseLiteral _ => simp [evalYarvStep] at hstep
  | setlocal idx =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons v rest =>
      simp [evalYarvStep] at hstep
      rcases hstep with ⟨_, _, rfl⟩
      intro i u hsu
      have hnone : staticLocals idx = none := hnowrite
      have hne : i ≠ idx := by
        intro heq
        subst heq
        rw [hnone] at hsu
        cases hsu
      simp [updateLocal, beq_iff_eq, hne]
      exact hagree i u hsu
  | putobject _ | getlocal _ | opt_plus | opt_minus | opt_mult | opt_div | opt_mod | opt_lt | opt_le
  | arrayInclude _ | literalInclude _ | arrayMember | arrayTest _ | arrayCompare _ _ _ _
  | opt_gt | opt_ge | opt_eq | opt_neq | opt_not | newarray _ | opt_length | opt_empty_p | opt_aref
  | branchunless _ | branchif _ | jump _ | dup | pop | leave =>
    have hloc := evalYarvStep_locals_eq_of_ne_setlocal _ pc pc' stack stack' dynLocals dynLocals'
      (fun _ h => by cases h) hstep
    rw [hloc]
    exact hagree

/-- Universal Partial Evaluation Soundness Theorem (`∀ fuel prog staticLocals dynLocals`):
specializing YARV bytecode against static local bindings produces the exact same
outcome as running the original bytecode for ALL dynamic inputs. -/
theorem specializeYarvLoop_sound (fuel : Nat) (prog : List YarvInstr)
    (staticLocals : Nat → Option YarvVal) (pc : Nat) (stack : List YarvVal)
    (dynLocals : Nat → YarvVal)
    (hnowrite : progNoStaticWrites prog staticLocals)
    (hagree : envAgrees staticLocals dynLocals) :
    evalYarvLoop fuel (specializeYarv prog staticLocals) pc stack dynLocals =
      evalYarvLoop fuel prog pc stack dynLocals := by
  induction fuel generalizing pc stack dynLocals with
  | zero => rfl
  | succ f ih =>
    unfold evalYarvLoop specializeYarv
    rw [List.getElem?_map]
    cases hget : prog[pc]? with
    | none => rfl
    | some instr =>
      simp only [Option.map_some]
      rw [specializeInstr_step_eq staticLocals dynLocals instr pc stack hagree]
      cases hstep : evalYarvStep instr pc stack dynLocals with
      | inl outcome => rfl
      | inr next =>
        rcases next with ⟨pc', stack', dynLocals'⟩
        have hmem : instr ∈ prog := List.mem_of_getElem? hget
        have hagree' : envAgrees staticLocals dynLocals' :=
          evalYarvStep_preserves_envAgrees staticLocals dynLocals dynLocals' instr
            pc pc' stack stack' hagree (hnowrite instr hmem) hstep
        exact ih pc' stack' dynLocals' hagree'

theorem specializeYarv_sound (fuel : Nat) (prog : List YarvInstr)
    (staticLocals : Nat → Option YarvVal) (dynLocals : Nat → YarvVal)
    (hnowrite : progNoStaticWrites prog staticLocals)
    (hagree : envAgrees staticLocals dynLocals) :
    evalYarv fuel (specializeYarv prog staticLocals) dynLocals =
      evalYarv fuel prog dynLocals :=
  specializeYarvLoop_sound fuel prog staticLocals 0 [] dynLocals hnowrite hagree

/-! ## Sound Dead-Branch Pruning (`#189`) -/

theorem deadBranchUnless_true_step (pc target : Nat) (stack : List YarvVal)
    (locals : Nat → YarvVal) :
    evalYarvStep (.branchunless target) pc (.bool true :: stack) locals =
      .inr (pc + 1, stack, locals) := rfl

theorem deadBranchUnless_false_step (pc target : Nat) (stack : List YarvVal)
    (locals : Nat → YarvVal) :
    evalYarvStep (.branchunless target) pc (.bool false :: stack) locals =
      .inr (target, stack, locals) := rfl

/-! ## Low-Level (YARV) <-> High-Level (Ruby Expr IR) Refinement (`#190`) -/

inductive HighExpr where
  | litInt (n : Int)
  | litBool (b : Bool)
  | var (idx : Nat)
  | add (a b : HighExpr)
  | sub (a b : HighExpr)
  | mul (a b : HighExpr)
  | floorDiv (a b : HighExpr)
  | floorMod (a b : HighExpr)
  | lt (a b : HighExpr)
  | le (a b : HighExpr)
  | eq (a b : HighExpr)
  | litStr (s : String)
  | gt (a b : HighExpr)
  | ge (a b : HighExpr)
  | neq (a b : HighExpr)
  | boolNot (a : HighExpr)
  | strAppend (a b : HighExpr)
  | strLen (a : HighExpr)
  | arr2 (a b : HighExpr)
  | arrLen (a : HighExpr)
  | arrAref (a i : HighExpr)
  deriving DecidableEq, Repr, Inhabited

def evalHighExpr (env : Nat → YarvVal) : HighExpr → Option YarvVal
  | .litInt n => some (.int n)
  | .litBool b => some (.bool b)
  | .litStr s => some (.str s)
  | .var idx => some (env idx)
  | .add a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some (.int x), some (.int y) => some (.int (x + y))
    | _, _ => none
  | .sub a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some (.int x), some (.int y) => some (.int (x - y))
    | _, _ => none
  | .mul a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some (.int x), some (.int y) => some (.int (x * y))
    | _, _ => none
  | .floorDiv a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some (.int x), some (.int y) => if y == 0 then none else some (.int (Int.fdiv x y))
    | _, _ => none
  | .floorMod a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some (.int x), some (.int y) => if y == 0 then none else some (.int (Int.fmod x y))
    | _, _ => none
  | .lt a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some (.int x), some (.int y) => some (.bool (decide (x < y)))
    | _, _ => none
  | .le a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some (.int x), some (.int y) => some (.bool (decide (x ≤ y)))
    | _, _ => none
  | .gt a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some (.int x), some (.int y) => some (.bool (decide (y < x)))
    | _, _ => none
  | .ge a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some (.int x), some (.int y) => some (.bool (decide (y ≤ x)))
    | _, _ => none
  | .eq a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some x, some y => some (.bool (x == y))
    | _, _ => none
  | .neq a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some x, some y => some (.bool (x != y))
    | _, _ => none
  | .boolNot a =>
    match evalHighExpr env a with
    | some v => some (.bool (!isTruthy v))
    | none => none
  | .strAppend a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some (.str x), some (.str y) => some (.str (x ++ y))
    | _, _ => none
  | .strLen a =>
    match evalHighExpr env a with
    | some (.str s) => some (.int (Int.ofNat s.length))
    | _ => none
  | .arr2 a b =>
    match evalHighExpr env a, evalHighExpr env b with
    | some x, some y => some (.arr [x, y])
    | _, _ => none
  | .arrLen a =>
    match evalHighExpr env a with
    | some (.arr xs) => some (.int (Int.ofNat xs.length))
    | some (.str s) => some (.int (Int.ofNat s.length))
    | _ => none
  | .arrAref a i =>
    match evalHighExpr env a, evalHighExpr env i with
    | some (.arr xs), some (.int idx) =>
      if idx < 0 then
        let pos : Int := Int.ofNat xs.length + idx
        if pos < 0 then some .nilVal
        else some ((xs[pos.toNat]?).getD .nilVal)
      else
        some ((xs[idx.toNat]?).getD .nilVal)
    | _, _ => none

def compileHighExpr : HighExpr → List YarvInstr
  | .litInt n => [.putobject (.int n)]
  | .litBool b => [.putobject (.bool b)]
  | .litStr s => [.putobject (.str s)]
  | .var idx => [.getlocal idx]
  | .add a b => compileHighExpr a ++ compileHighExpr b ++ [.opt_plus]
  | .sub a b => compileHighExpr a ++ compileHighExpr b ++ [.opt_minus]
  | .floorDiv a b => compileHighExpr a ++ compileHighExpr b ++ [.opt_div]
  | .floorMod a b => compileHighExpr a ++ compileHighExpr b ++ [.opt_mod]
  | .mul a b => compileHighExpr a ++ compileHighExpr b ++ [.opt_mult]
  | .lt a b => compileHighExpr a ++ compileHighExpr b ++ [.opt_lt]
  | .le a b => compileHighExpr a ++ compileHighExpr b ++ [.opt_le]
  | .gt a b => compileHighExpr a ++ compileHighExpr b ++ [.opt_gt]
  | .ge a b => compileHighExpr a ++ compileHighExpr b ++ [.opt_ge]
  | .eq a b => compileHighExpr a ++ compileHighExpr b ++ [.opt_eq]
  | .neq a b => compileHighExpr a ++ compileHighExpr b ++ [.opt_neq]
  | .boolNot a => compileHighExpr a ++ [.opt_not]
  | .strAppend a b => compileHighExpr a ++ compileHighExpr b ++ [.opt_plus]
  | .strLen a => compileHighExpr a ++ [.opt_length]
  | .arr2 a b => compileHighExpr a ++ compileHighExpr b ++ [.newarray 2]
  | .arrLen a => compileHighExpr a ++ [.opt_length]
  | .arrAref a i => compileHighExpr a ++ compileHighExpr i ++ [.opt_aref]

/-- Straight-line YARV execution helper for compiled expression fragments. -/
def execStraight : List YarvInstr → List YarvVal → (Nat → YarvVal) → Option (List YarvVal)
  | [], stack, _ => some stack
  | instr :: rest, stack, locals =>
    match evalYarvStep instr 0 stack locals with
    | .inr (_, stack', locals') => execStraight rest stack' locals'
    | .inl _ => none

theorem execStraight_append (xs ys : List YarvInstr) (stack : List YarvVal)
    (locals : Nat → YarvVal) (hnoSet : ∀ i ∈ xs, ∀ idx, i ≠ .setlocal idx) :
    execStraight (xs ++ ys) stack locals =
      match execStraight xs stack locals with
      | some stack' => execStraight ys stack' locals
      | none => none := by
  induction xs generalizing stack with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, execStraight]
    have hx : ∀ idx, x ≠ .setlocal idx := hnoSet x (List.mem_cons_self ..)
    have hxs : ∀ i ∈ xs, ∀ idx, i ≠ .setlocal idx :=
      fun i hi => hnoSet i (List.mem_cons_of_mem x hi)
    cases hstep : evalYarvStep x 0 stack locals with
    | inl _ => rfl
    | inr next =>
      rcases next with ⟨_, stack', locals'⟩
      have hloc : locals' = locals :=
        evalYarvStep_locals_eq_of_ne_setlocal x 0 _ stack stack' locals locals' hx hstep
      subst hloc
      exact ih stack' hxs

theorem compileHighExpr_no_setlocal (e : HighExpr) :
    ∀ i ∈ compileHighExpr e, ∀ idx, i ≠ .setlocal idx := by
  induction e with
  | litInt _ | litBool _ | litStr _ | var _ =>
    intro i hi idx
    simp [compileHighExpr] at hi
    subst hi
    intro h; cases h
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | floorDiv a b iha ihb | floorMod a b iha ihb
  | lt a b iha ihb | le a b iha ihb | gt a b iha ihb | ge a b iha ihb
  | eq a b iha ihb | neq a b iha ihb | strAppend a b iha ihb
  | arr2 a b iha ihb | arrAref a b iha ihb =>
    intro i hi idx
    simp only [compileHighExpr, List.mem_append, List.mem_singleton] at hi
    rcases hi with (ha | hb) | heq
    · exact iha i ha idx
    · exact ihb i hb idx
    · subst heq; intro h; cases h
  | boolNot a iha | strLen a iha | arrLen a iha =>
    intro i hi idx
    simp only [compileHighExpr, List.mem_append, List.mem_singleton] at hi
    rcases hi with ha | heq
    · exact iha i ha idx
    · subst heq; intro h; cases h

/-- Universal Low-Level (CRuby YARV) <-> High-Level (Ruby Expr IR) Refinement Theorem:
for EVERY high-level expression `e` and EVERY environment `env`, if `evalHighExpr env e = some v`,
then executing `compileHighExpr e` on the CRuby YARV stack machine pushes `v` onto the stack. -/
theorem compileHighExpr_refines_evalHighExpr (e : HighExpr) (env : Nat → YarvVal)
    (stack : List YarvVal) (v : YarvVal)
    (heval : evalHighExpr env e = some v) :
    execStraight (compileHighExpr e) stack env = some (v :: stack) := by
  induction e generalizing stack v with
  | litInt n =>
    simp [evalHighExpr] at heval; subst heval
    simp [compileHighExpr, execStraight, evalYarvStep]
  | litBool b =>
    simp [evalHighExpr] at heval; subst heval
    simp [compileHighExpr, execStraight, evalYarvStep]
  | var idx =>
    simp [evalHighExpr] at heval; subst heval
    simp [compileHighExpr, execStraight, evalYarvStep]
  | add a b iha ihb =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | int x =>
        cases hb : evalHighExpr env b with
        | none => simp [ha, hb] at heval
        | some vb =>
          cases vb with
          | int y =>
            simp [ha, hb] at heval; subst heval
            simp only [compileHighExpr]
            rw [execStraight_append _ _ _ _ (by
              intro i hi idx
              simp only [List.mem_append] at hi
              rcases hi with h1 | h2
              · exact compileHighExpr_no_setlocal a i h1 idx
              · exact compileHighExpr_no_setlocal b i h2 idx)]
            rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
            rw [iha stack (.int x) ha]; dsimp only
            rw [ihb (.int x :: stack) (.int y) hb]
            simp [execStraight, evalYarvStep]
          | bool _ | str _ | arr _ | nilVal => simp [ha, hb] at heval
      | bool _ | str _ | arr _ | nilVal => simp [ha] at heval
  | sub a b iha ihb =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | int x =>
        cases hb : evalHighExpr env b with
        | none => simp [ha, hb] at heval
        | some vb =>
          cases vb with
          | int y =>
            simp [ha, hb] at heval; subst heval
            simp only [compileHighExpr]
            rw [execStraight_append _ _ _ _ (by
              intro i hi idx
              simp only [List.mem_append] at hi
              rcases hi with h1 | h2
              · exact compileHighExpr_no_setlocal a i h1 idx
              · exact compileHighExpr_no_setlocal b i h2 idx)]
            rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
            rw [iha stack (.int x) ha]; dsimp only
            rw [ihb (.int x :: stack) (.int y) hb]
            simp [execStraight, evalYarvStep]
          | bool _ | str _ | arr _ | nilVal => simp [ha, hb] at heval
      | bool _ | str _ | arr _ | nilVal => simp [ha] at heval
  | mul a b iha ihb =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | int x =>
        cases hb : evalHighExpr env b with
        | none => simp [ha, hb] at heval
        | some vb =>
          cases vb with
          | int y =>
            simp [ha, hb] at heval; subst heval
            simp only [compileHighExpr]
            rw [execStraight_append _ _ _ _ (by
              intro i hi idx
              simp only [List.mem_append] at hi
              rcases hi with h1 | h2
              · exact compileHighExpr_no_setlocal a i h1 idx
              · exact compileHighExpr_no_setlocal b i h2 idx)]
            rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
            rw [iha stack (.int x) ha]; dsimp only
            rw [ihb (.int x :: stack) (.int y) hb]
            simp [execStraight, evalYarvStep]
          | bool _ | str _ | arr _ | nilVal => simp [ha, hb] at heval
      | bool _ | str _ | arr _ | nilVal => simp [ha] at heval
  | floorDiv a b iha ihb | floorMod a b iha ihb =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | int x =>
        cases hb : evalHighExpr env b with
        | none => simp [ha, hb] at heval
        | some vb =>
          cases vb with
          | int y =>
            by_cases zero : y = 0
            · simp [ha, hb, zero] at heval
            simp [ha, hb, zero] at heval; subst heval
            simp only [compileHighExpr]
            rw [execStraight_append _ _ _ _ (by
              intro i hi idx
              simp only [List.mem_append] at hi
              rcases hi with h1 | h2
              · exact compileHighExpr_no_setlocal a i h1 idx
              · exact compileHighExpr_no_setlocal b i h2 idx)]
            rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
            rw [iha stack (.int x) ha]; dsimp only
            rw [ihb (.int x :: stack) (.int y) hb]
            simp [execStraight, evalYarvStep, zero]
          | bool _ | str _ | arr _ | nilVal => simp [ha, hb] at heval
      | bool _ | str _ | arr _ | nilVal => simp [ha] at heval
  | lt a b iha ihb =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | int x =>
        cases hb : evalHighExpr env b with
        | none => simp [ha, hb] at heval
        | some vb =>
          cases vb with
          | int y =>
            simp [ha, hb] at heval; subst heval
            simp only [compileHighExpr]
            rw [execStraight_append _ _ _ _ (by
              intro i hi idx
              simp only [List.mem_append] at hi
              rcases hi with h1 | h2
              · exact compileHighExpr_no_setlocal a i h1 idx
              · exact compileHighExpr_no_setlocal b i h2 idx)]
            rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
            rw [iha stack (.int x) ha]; dsimp only
            rw [ihb (.int x :: stack) (.int y) hb]
            simp [execStraight, evalYarvStep]
          | bool _ | str _ | arr _ | nilVal => simp [ha, hb] at heval
      | bool _ | str _ | arr _ | nilVal => simp [ha] at heval
  | le a b iha ihb =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | int x =>
        cases hb : evalHighExpr env b with
        | none => simp [ha, hb] at heval
        | some vb =>
          cases vb with
          | int y =>
            simp [ha, hb] at heval; subst heval
            simp only [compileHighExpr]
            rw [execStraight_append _ _ _ _ (by
              intro i hi idx
              simp only [List.mem_append] at hi
              rcases hi with h1 | h2
              · exact compileHighExpr_no_setlocal a i h1 idx
              · exact compileHighExpr_no_setlocal b i h2 idx)]
            rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
            rw [iha stack (.int x) ha]; dsimp only
            rw [ihb (.int x :: stack) (.int y) hb]
            simp [execStraight, evalYarvStep]
          | bool _ | str _ | arr _ | nilVal => simp [ha, hb] at heval
      | bool _ | str _ | arr _ | nilVal => simp [ha] at heval
  | eq a b iha ihb =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases hb : evalHighExpr env b with
      | none => simp [ha, hb] at heval
      | some vb =>
        simp [ha, hb] at heval; subst heval
        simp only [compileHighExpr]
        rw [execStraight_append _ _ _ _ (by
          intro i hi idx
          simp only [List.mem_append] at hi
          rcases hi with h1 | h2
          · exact compileHighExpr_no_setlocal a i h1 idx
          · exact compileHighExpr_no_setlocal b i h2 idx)]
        rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
        rw [iha stack va ha]; dsimp only
        rw [ihb (va :: stack) vb hb]
        simp [execStraight, evalYarvStep]
  | litStr s =>
    simp [evalHighExpr] at heval; subst heval
    simp [compileHighExpr, execStraight, evalYarvStep]
  | gt a b iha ihb =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | int x =>
        cases hb : evalHighExpr env b with
        | none => simp [ha, hb] at heval
        | some vb =>
          cases vb with
          | int y =>
            simp [ha, hb] at heval; subst heval
            simp only [compileHighExpr]
            rw [execStraight_append _ _ _ _ (by
              intro i hi idx
              simp only [List.mem_append] at hi
              rcases hi with h1 | h2
              · exact compileHighExpr_no_setlocal a i h1 idx
              · exact compileHighExpr_no_setlocal b i h2 idx)]
            rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
            rw [iha stack (.int x) ha]; dsimp only
            rw [ihb (.int x :: stack) (.int y) hb]
            simp [execStraight, evalYarvStep]
          | bool _ | str _ | arr _ | nilVal => simp [ha, hb] at heval
      | bool _ | str _ | arr _ | nilVal => simp [ha] at heval
  | ge a b iha ihb =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | int x =>
        cases hb : evalHighExpr env b with
        | none => simp [ha, hb] at heval
        | some vb =>
          cases vb with
          | int y =>
            simp [ha, hb] at heval; subst heval
            simp only [compileHighExpr]
            rw [execStraight_append _ _ _ _ (by
              intro i hi idx
              simp only [List.mem_append] at hi
              rcases hi with h1 | h2
              · exact compileHighExpr_no_setlocal a i h1 idx
              · exact compileHighExpr_no_setlocal b i h2 idx)]
            rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
            rw [iha stack (.int x) ha]; dsimp only
            rw [ihb (.int x :: stack) (.int y) hb]
            simp [execStraight, evalYarvStep]
          | bool _ | str _ | arr _ | nilVal => simp [ha, hb] at heval
      | bool _ | str _ | arr _ | nilVal => simp [ha] at heval
  | neq a b iha ihb =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases hb : evalHighExpr env b with
      | none => simp [ha, hb] at heval
      | some vb =>
        simp [ha, hb] at heval; subst heval
        simp only [compileHighExpr]
        rw [execStraight_append _ _ _ _ (by
          intro i hi idx
          simp only [List.mem_append] at hi
          rcases hi with h1 | h2
          · exact compileHighExpr_no_setlocal a i h1 idx
          · exact compileHighExpr_no_setlocal b i h2 idx)]
        rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
        rw [iha stack va ha]; dsimp only
        rw [ihb (va :: stack) vb hb]
        simp [execStraight, evalYarvStep]
  | boolNot a iha =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      simp [ha] at heval; subst heval
      simp only [compileHighExpr]
      rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
      rw [iha stack va ha]; dsimp only
      simp [execStraight, evalYarvStep]
  | strAppend a b iha ihb =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | str x =>
        cases hb : evalHighExpr env b with
        | none => simp [ha, hb] at heval
        | some vb =>
          cases vb with
          | str y =>
            simp [ha, hb] at heval; subst heval
            simp only [compileHighExpr]
            rw [execStraight_append _ _ _ _ (by
              intro i hi idx
              simp only [List.mem_append] at hi
              rcases hi with h1 | h2
              · exact compileHighExpr_no_setlocal a i h1 idx
              · exact compileHighExpr_no_setlocal b i h2 idx)]
            rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
            rw [iha stack (.str x) ha]; dsimp only
            rw [ihb (.str x :: stack) (.str y) hb]
            simp [execStraight, evalYarvStep]
          | int _ | bool _ | arr _ | nilVal => simp [ha, hb] at heval
      | int _ | bool _ | arr _ | nilVal => simp [ha] at heval
  | strLen a iha =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | str s =>
        simp [ha] at heval; subst heval
        simp only [compileHighExpr]
        rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
        rw [iha stack (.str s) ha]; dsimp only
        simp [execStraight, evalYarvStep]
      | int _ | bool _ | arr _ | nilVal => simp [ha] at heval
  | arr2 a b iha ihb =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases hb : evalHighExpr env b with
      | none => simp [ha, hb] at heval
      | some vb =>
        simp [ha, hb] at heval; subst heval
        simp only [compileHighExpr]
        rw [execStraight_append _ _ _ _ (by
          intro i hi idx
          simp only [List.mem_append] at hi
          rcases hi with h1 | h2
          · exact compileHighExpr_no_setlocal a i h1 idx
          · exact compileHighExpr_no_setlocal b i h2 idx)]
        rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
        rw [iha stack va ha]; dsimp only
        rw [ihb (va :: stack) vb hb]
        have hlen : ¬ (stack.length + 1 + 1 < 2) := by omega
        simp [execStraight, evalYarvStep, hlen]
  | arrLen a iha =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | arr xs =>
        simp [ha] at heval; subst heval
        simp only [compileHighExpr]
        rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
        rw [iha stack (.arr xs) ha]; dsimp only
        simp [execStraight, evalYarvStep]
      | str s =>
        simp [ha] at heval; subst heval
        simp only [compileHighExpr]
        rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
        rw [iha stack (.str s) ha]; dsimp only
        simp [execStraight, evalYarvStep]
      | int _ | bool _ | nilVal => simp [ha] at heval
  | arrAref a iExpr iha ihi =>
    simp only [evalHighExpr] at heval
    cases ha : evalHighExpr env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | arr xs =>
        cases hi : evalHighExpr env iExpr with
        | none => simp [ha, hi] at heval
        | some vi =>
          cases vi with
          | int idx =>
            by_cases hneg : idx < 0
            · by_cases hpos : Int.ofNat xs.length + idx < 0
              · simp only [ha, hi, ite_eq_left hneg] at heval
                simp only [ite_eq_left hpos] at heval
                injection heval with hval
                subst hval
                simp only [compileHighExpr]
                rw [execStraight_append _ _ _ _ (by
                  intro k hk j
                  simp only [List.mem_append] at hk
                  rcases hk with h1 | h2
                  · exact compileHighExpr_no_setlocal a k h1 j
                  · exact compileHighExpr_no_setlocal iExpr k h2 j)]
                rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
                rw [iha stack (.arr xs) ha]; dsimp only
                rw [ihi (.arr xs :: stack) (.int idx) hi]
                have hpos' : ((xs.length : Int) + idx) < 0 := hpos
                simp [execStraight, evalYarvStep, hneg, hpos']
              · simp only [ha, hi, ite_eq_left hneg] at heval
                simp only [ite_eq_right hpos] at heval
                injection heval with hval
                subst hval
                simp only [compileHighExpr]
                rw [execStraight_append _ _ _ _ (by
                  intro k hk j
                  simp only [List.mem_append] at hk
                  rcases hk with h1 | h2
                  · exact compileHighExpr_no_setlocal a k h1 j
                  · exact compileHighExpr_no_setlocal iExpr k h2 j)]
                rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
                rw [iha stack (.arr xs) ha]; dsimp only
                rw [ihi (.arr xs :: stack) (.int idx) hi]
                have hpos' : ¬ ((xs.length : Int) + idx) < 0 := hpos
                simp [execStraight, evalYarvStep, hneg, hpos']
            · simp only [ha, hi, ite_eq_right hneg] at heval
              injection heval with hval
              subst hval
              simp only [compileHighExpr]
              rw [execStraight_append _ _ _ _ (by
                intro k hk j
                simp only [List.mem_append] at hk
                rcases hk with h1 | h2
                · exact compileHighExpr_no_setlocal a k h1 j
                · exact compileHighExpr_no_setlocal iExpr k h2 j)]
              rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a)]
              rw [iha stack (.arr xs) ha]; dsimp only
              rw [ihi (.arr xs :: stack) (.int idx) hi]
              simp [execStraight, evalYarvStep, hneg]
          | bool _ | str _ | arr _ | nilVal => simp [ha, hi] at heval
      | int _ | bool _ | str _ | nilVal => simp [ha] at heval

def instrIsStraight : YarvInstr → Bool
  | .putobject _ => true
  | .getlocal _ => true
  | .setlocal _ => false
  | .opt_plus => true
  | .opt_minus => true
  | .opt_mult => true
  | .opt_div => true
  | .opt_mod => true
  | .opt_lt => true
  | .opt_le => true
  | .opt_gt => true
  | .opt_ge => true
  | .opt_eq => true
  | .opt_neq => true
  | .opt_not => true
  | .newarray _ => true
  | .opt_length => true
  | .opt_empty_p => true
  | .arrayInclude _ | .literalInclude _ | .arrayMember | .arrayTest _ | .arrayCompare _ _ _ _ => true
  | .opt_aref => true
  | .branchunless _ => false
  | .branchif _ => false
  | .jump _ => false
  | .dup | .pop => true
  | .leave | .raiseLiteral _ => false

theorem compileHighExpr_all_straight (e : HighExpr) :
    ∀ i ∈ compileHighExpr e, instrIsStraight i = true := by
  induction e with
  | litInt _ | litBool _ | litStr _ | var _ =>
    intro i hi
    simp [compileHighExpr] at hi
    subst hi
    simp [instrIsStraight]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | floorDiv a b iha ihb | floorMod a b iha ihb
  | lt a b iha ihb | le a b iha ihb | gt a b iha ihb | ge a b iha ihb
  | eq a b iha ihb | neq a b iha ihb | strAppend a b iha ihb
  | arr2 a b iha ihb | arrAref a b iha ihb =>
    intro i hi
    simp only [compileHighExpr, List.mem_append, List.mem_singleton] at hi
    rcases hi with (ha | hb) | heq
    · exact iha i ha
    · exact ihb i hb
    · subst heq; simp [instrIsStraight]
  | boolNot a iha | strLen a iha | arrLen a iha =>
    intro i hi
    simp only [compileHighExpr, List.mem_append, List.mem_singleton] at hi
    rcases hi with ha | heq
    · exact iha i ha
    · subst heq; simp [instrIsStraight]

theorem evalYarvStep_straight_pc (instr : YarvInstr) (pc : Nat) (stack : List YarvVal)
    (locals : Nat → YarvVal) (stack' : List YarvVal)
    (hstraight : instrIsStraight instr = true) :
    evalYarvStep instr pc stack locals = .inr (pc + 1, stack', locals) ↔
      evalYarvStep instr 0 stack locals = .inr (1, stack', locals) := by
  cases instr with
  | setlocal _ | branchunless _ | branchif _ | jump _ | leave | raiseLiteral _ =>
    simp [instrIsStraight] at hstraight
  | opt_aref =>
    cases stack with
    | nil => simp [evalYarvStep]
    | cons v rest =>
      cases v with
      | int i =>
        cases rest with
        | nil => simp [evalYarvStep]
        | cons w rest2 =>
          cases w with
          | arr xs =>
            by_cases h1 : i < 0 <;> by_cases h2 : (xs.length : Int) + i < 0 <;>
              simp [evalYarvStep, h1, h2]
          | int _ | bool _ | str _ | nilVal => simp [evalYarvStep]
      | bool _ | str _ | arr _ | nilVal => simp [evalYarvStep]
  | opt_div | opt_mod =>
    cases stack with
    | nil => simp [evalYarvStep]
    | cons v rest =>
      cases v with
      | int b =>
        cases rest with
        | nil => simp [evalYarvStep]
        | cons w rest2 =>
          cases w with
          | int a =>
            by_cases h : b = 0 <;> simp [evalYarvStep, h]
          | bool _ | str _ | arr _ | nilVal => simp [evalYarvStep]
      | bool _ | str _ | arr _ | nilVal => simp [evalYarvStep]
  | newarray n =>
    by_cases h : stack.length < n <;> simp [evalYarvStep, h]
  | _ =>
    simp only [evalYarvStep]
    repeat (first | split | simp_all)

theorem evalYarvStep_straight_succ (instr : YarvInstr) (pc pc' : Nat)
    (stack stack' : List YarvVal) (locals locals' : Nat → YarvVal)
    (hstraight : instrIsStraight instr = true)
    (hstep : evalYarvStep instr pc stack locals = .inr (pc', stack', locals')) :
    pc' = pc + 1 := by
  cases instr with
  | setlocal _ | branchunless _ | branchif _ | jump _ | leave | raiseLiteral _ =>
    simp [instrIsStraight] at hstraight
  | opt_aref =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons v rest =>
      cases v with
      | int i =>
        cases rest with
        | nil => simp [evalYarvStep] at hstep
        | cons w rest2 =>
          cases w with
          | arr xs =>
            by_cases h1 : i < 0
            · by_cases h2 : (xs.length : Int) + i < 0
              · simp [evalYarvStep, h1, h2] at hstep
                simp_all
              · simp [evalYarvStep, h1, h2] at hstep
                simp_all
            · simp [evalYarvStep, h1] at hstep
              simp_all
          | int _ | bool _ | str _ | nilVal => simp [evalYarvStep] at hstep
      | bool _ | str _ | arr _ | nilVal => simp [evalYarvStep] at hstep
  | opt_div | opt_mod =>
    cases stack with
    | nil => simp [evalYarvStep] at hstep
    | cons v rest =>
      cases v with
      | int b =>
        cases rest with
        | nil => simp [evalYarvStep] at hstep
        | cons w rest2 =>
          cases w with
          | int a =>
            by_cases h : b = 0
            · simp [evalYarvStep, h] at hstep
            · simp [evalYarvStep, h] at hstep
              simp_all
          | bool _ | str _ | arr _ | nilVal => simp [evalYarvStep] at hstep
      | bool _ | str _ | arr _ | nilVal => simp [evalYarvStep] at hstep
  | newarray n =>
    by_cases h : stack.length < n
    · simp [evalYarvStep, h] at hstep
    · simp [evalYarvStep, h] at hstep
      simp_all
  | _ =>
    simp only [evalYarvStep] at hstep
    repeat (first | split at hstep | simp_all)

theorem evalYarvLoop_append_straight (pre xs suf : List YarvInstr)
    (stack stack' : List YarvVal) (locals : Nat → YarvVal) (extra : Nat)
    (hstraight : ∀ i ∈ xs, instrIsStraight i = true)
    (hexec : execStraight xs stack locals = some stack') :
    evalYarvLoop (xs.length + extra) (pre ++ xs ++ suf) pre.length stack locals =
      evalYarvLoop extra (pre ++ xs ++ suf) (pre.length + xs.length) stack' locals := by
  induction xs generalizing pre stack locals with
  | nil =>
    simp [execStraight] at hexec
    rw [← hexec]
    simp
  | cons x tail ih =>
    have hxstraight : instrIsStraight x = true := hstraight x (List.mem_cons_self ..)
    have htailstraight : ∀ i ∈ tail, instrIsStraight i = true :=
      fun i hi => hstraight i (List.mem_cons_of_mem x hi)
    simp only [execStraight] at hexec
    cases hxstep : evalYarvStep x 0 stack locals with
    | inl bad => simp [hxstep] at hexec
    | inr res =>
      rcases res with ⟨pc0, stack1, locals1⟩
      simp only [hxstep] at hexec
      have hpc0 : pc0 = 1 := by
        have hsucc := evalYarvStep_straight_succ x 0 pc0 stack stack1 locals locals1 hxstraight hxstep
        simpa using hsucc
      have hnoset : ∀ idx, x ≠ .setlocal idx := by
        intro idx h; subst h; simp [instrIsStraight] at hxstraight
      have hloc1 : locals1 = locals :=
        evalYarvStep_locals_eq_of_ne_setlocal x 0 pc0 stack stack1 locals locals1 hnoset hxstep
      rw [hpc0, hloc1] at hxstep
      rw [hloc1] at hexec
      have hxstepPre : evalYarvStep x pre.length stack locals =
          .inr (pre.length + 1, stack1, locals) := by
        rw [evalYarvStep_straight_pc x pre.length stack locals stack1 hxstraight]
        exact hxstep
      have hget : (pre ++ (x :: tail) ++ suf)[pre.length]? = some x := by
        simp
      have hfuel : (x :: tail).length + extra = (tail.length + extra) + 1 := by
        simp [List.length_cons]; omega
      have hlhs : evalYarvLoop ((x :: tail).length + extra)
            (pre ++ (x :: tail) ++ suf) pre.length stack locals =
          evalYarvLoop (tail.length + extra) (pre ++ (x :: tail) ++ suf)
            (pre.length + 1) stack1 locals := by
        conv =>
          lhs
          rw [hfuel]
          unfold evalYarvLoop
          rw [hget]
          dsimp only
          rw [hxstepPre]
          dsimp only
      rw [hlhs]
      have hprog : pre ++ (x :: tail) ++ suf =
          (pre ++ [x]) ++ tail ++ suf := by simp [List.append_assoc]
      have hpc : pre.length + 1 = (pre ++ [x]).length := by simp
      have hpc2 : pre.length + (x :: tail).length =
          (pre ++ [x]).length + tail.length := by
        simp [List.length_cons]
        omega
      rw [hprog, hpc, hpc2]
      exact ih (pre ++ [x]) stack1 locals htailstraight hexec

theorem getElem?_append_length {α : Type} (xs ys : List α) :
    (xs ++ ys)[xs.length]? = ys[0]? := by
  rw [List.getElem?_append_right (Nat.le_refl xs.length)]
  simp

theorem evalYarvLoop_step_inr (fuel : Nat) (prog : List YarvInstr)
    (pc pc' : Nat) (stack stack' : List YarvVal) (locals locals' : Nat → YarvVal)
    (instr : YarvInstr) (hfuel : 0 < fuel)
    (hget : prog[pc]? = some instr)
    (hstep : evalYarvStep instr pc stack locals = .inr (pc', stack', locals')) :
    evalYarvLoop fuel prog pc stack locals =
      evalYarvLoop (fuel - 1) prog pc' stack' locals' := by
  obtain ⟨f, hf⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [hf]
  unfold evalYarvLoop
  rw [hget]
  simp only [hstep]
  conv =>
    lhs
    unfold evalYarvLoop
  simp

theorem evalYarvLoop_step_inl (fuel : Nat) (prog : List YarvInstr)
    (pc : Nat) (stack : List YarvVal) (locals : Nat → YarvVal)
    (instr : YarvInstr) (outcome : YarvOutcome) (hfuel : 0 < fuel)
    (hget : prog[pc]? = some instr)
    (hstep : evalYarvStep instr pc stack locals = .inl outcome) :
    evalYarvLoop fuel prog pc stack locals = outcome := by
  obtain ⟨f, hf⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [hf]
  unfold evalYarvLoop
  rw [hget]
  simp [hstep]

def compileHighIte (c t e : HighExpr) : List YarvInstr :=
  let cc := compileHighExpr c
  let ct := compileHighExpr t
  let ce := compileHighExpr e
  let elseTarget := cc.length + 1 + ct.length + 1
  let exitTarget := elseTarget + ce.length
  cc ++ [.branchunless elseTarget] ++ ct ++ [.jump exitTarget] ++ ce ++ [.leave]

theorem compileHighIte_refines_evalHighExpr_true
    (c t e : HighExpr) (env : Nat → YarvVal) (vc vt : YarvVal) (fuel : Nat)
    (hc : evalHighExpr env c = some vc)
    (htruth : isTruthy vc = true)
    (ht : evalHighExpr env t = some vt)
    (hfuel : (compileHighExpr c).length + 1 + (compileHighExpr t).length + 2 ≤ fuel) :
    evalYarv fuel (compileHighIte c t e) env = .returned vt := by
  let cc := compileHighExpr c
  let ct := compileHighExpr t
  let ce := compileHighExpr e
  let elseTarget := cc.length + 1 + ct.length + 1
  let exitTarget := elseTarget + ce.length
  let rest2 := [.jump exitTarget] ++ (ce ++ [.leave])
  let suf := [.branchunless elseTarget] ++ (ct ++ rest2)
  let prog := cc ++ [.branchunless elseTarget] ++ ct ++ [.jump exitTarget] ++ ce ++ [.leave]
  change evalYarvLoop fuel prog 0 [] env = .returned vt
  have hfuel' : cc.length + 1 + ct.length + 2 ≤ fuel := hfuel
  have hccStraight : ∀ i ∈ cc, instrIsStraight i = true := by
    change ∀ i ∈ compileHighExpr c, instrIsStraight i = true
    exact compileHighExpr_all_straight c
  have hctStraight : ∀ i ∈ ct, instrIsStraight i = true := by
    change ∀ i ∈ compileHighExpr t, instrIsStraight i = true
    exact compileHighExpr_all_straight t
  have hccExec : execStraight cc [] env = some [vc] := by
    change execStraight (compileHighExpr c) [] env = some [vc]
    simpa using compileHighExpr_refines_evalHighExpr c env [] vc hc
  have hctExec : execStraight ct [] env = some [vt] := by
    change execStraight (compileHighExpr t) [] env = some [vt]
    simpa using compileHighExpr_refines_evalHighExpr t env [] vt ht
  obtain ⟨extra, hextra⟩ : ∃ n, fuel = cc.length + n := ⟨fuel - cc.length, by omega⟩
  rw [hextra]
  have hprog0 : prog = ([] ++ cc) ++ suf := by
    simp [prog, suf, rest2, List.append_assoc]
  rw [hprog0]
  have hl := evalYarvLoop_append_straight [] cc suf [] [vc] env extra hccStraight hccExec
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at hl
  change evalYarvLoop (cc.length + extra) (cc ++ suf) 0 [] env = .returned vt
  rw [hl]
  have hextraPos : 0 < extra := by omega
  have hgetBranch : (cc ++ suf)[cc.length]? = some (.branchunless elseTarget) := by
    rw [getElem?_append_length]
    simp [suf]
  have hstepBranch : evalYarvStep (.branchunless elseTarget) cc.length [vc] env =
      .inr (cc.length + 1, [], env) := by
    simp [evalYarvStep, htruth]
  have hbranch := evalYarvLoop_step_inr extra (cc ++ suf) cc.length (cc.length + 1)
    [vc] [] env env (.branchunless elseTarget) hextraPos hgetBranch hstepBranch
  rw [hbranch]
  let pre2 := cc ++ [.branchunless elseTarget]
  have hprog2 : cc ++ suf = pre2 ++ ct ++ rest2 := by
    simp [suf, pre2, rest2, List.append_assoc]
  have hpc2 : cc.length + 1 = pre2.length := by
    simp [pre2]
  rw [hprog2, hpc2]
  let extra2 := extra - 1 - ct.length
  have hextra2 : extra - 1 = ct.length + extra2 := by omega
  rw [hextra2]
  rw [evalYarvLoop_append_straight pre2 ct rest2 [] [vt] env extra2 hctStraight hctExec]
  have hextra2Pos : 0 < extra2 := by omega
  let jumpPc := pre2.length + ct.length
  have hgetJump : (pre2 ++ ct ++ rest2)[jumpPc]? = some (.jump exitTarget) := by
    have hidx : jumpPc = (pre2 ++ ct).length := by
      simp [jumpPc]
    rw [hidx, getElem?_append_length]
    simp [rest2]
  have hstepJump : evalYarvStep (.jump exitTarget) jumpPc [vt] env =
      .inr (exitTarget, [vt], env) := rfl
  have hjump := evalYarvLoop_step_inr extra2 (pre2 ++ ct ++ rest2) jumpPc exitTarget
    [vt] [vt] env env (.jump exitTarget) hextra2Pos hgetJump hstepJump
  rw [hjump]
  have hextra3Pos : 0 < extra2 - 1 := by omega
  let prefixLeave := pre2 ++ ct ++ [.jump exitTarget] ++ ce
  have hprogLeave : pre2 ++ ct ++ rest2 = prefixLeave ++ [.leave] := by
    simp [rest2, prefixLeave, List.append_assoc]
  have hexitLen : exitTarget = prefixLeave.length := by
    simp [exitTarget, elseTarget, prefixLeave, pre2, ct, ce, List.length_append]
    omega
  have hgetLeave : (pre2 ++ ct ++ rest2)[exitTarget]? = some .leave := by
    rw [hprogLeave, hexitLen, getElem?_append_length]
    simp
  have hstepLeave : evalYarvStep .leave exitTarget [vt] env = .inl (.returned vt) := rfl
  exact evalYarvLoop_step_inl (extra2 - 1) (pre2 ++ ct ++ rest2) exitTarget
    [vt] env .leave (.returned vt) hextra3Pos hgetLeave hstepLeave

theorem compileHighIte_refines_evalHighExpr_false
    (c t e : HighExpr) (env : Nat → YarvVal) (vc ve : YarvVal) (fuel : Nat)
    (hc : evalHighExpr env c = some vc)
    (hfalse : isTruthy vc = false)
    (he : evalHighExpr env e = some ve)
    (hfuel : (compileHighExpr c).length + 1 + (compileHighExpr e).length + 1 ≤ fuel) :
    evalYarv fuel (compileHighIte c t e) env = .returned ve := by
  let cc := compileHighExpr c
  let ct := compileHighExpr t
  let ce := compileHighExpr e
  let elseTarget := cc.length + 1 + ct.length + 1
  let exitTarget := elseTarget + ce.length
  let restFalse := ct ++ ([.jump exitTarget] ++ (ce ++ [.leave]))
  let suf := [.branchunless elseTarget] ++ restFalse
  let prog := cc ++ [.branchunless elseTarget] ++ ct ++ [.jump exitTarget] ++ ce ++ [.leave]
  change evalYarvLoop fuel prog 0 [] env = .returned ve
  have hfuel' : cc.length + 1 + ce.length + 1 ≤ fuel := hfuel
  have hccStraight : ∀ i ∈ cc, instrIsStraight i = true := by
    change ∀ i ∈ compileHighExpr c, instrIsStraight i = true
    exact compileHighExpr_all_straight c
  have hceStraight : ∀ i ∈ ce, instrIsStraight i = true := by
    change ∀ i ∈ compileHighExpr e, instrIsStraight i = true
    exact compileHighExpr_all_straight e
  have hccExec : execStraight cc [] env = some [vc] := by
    change execStraight (compileHighExpr c) [] env = some [vc]
    simpa using compileHighExpr_refines_evalHighExpr c env [] vc hc
  have hceExec : execStraight ce [] env = some [ve] := by
    change execStraight (compileHighExpr e) [] env = some [ve]
    simpa using compileHighExpr_refines_evalHighExpr e env [] ve he
  obtain ⟨extra, hextra⟩ : ∃ n, fuel = cc.length + n := ⟨fuel - cc.length, by omega⟩
  rw [hextra]
  have hprog0 : prog = ([] ++ cc) ++ suf := by
    simp [prog, suf, restFalse, List.append_assoc]
  rw [hprog0]
  have hl := evalYarvLoop_append_straight [] cc suf [] [vc] env extra hccStraight hccExec
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at hl
  change evalYarvLoop (cc.length + extra) (cc ++ suf) 0 [] env = .returned ve
  rw [hl]
  have hextraPos : 0 < extra := by omega
  have hgetBranch : (cc ++ suf)[cc.length]? = some (.branchunless elseTarget) := by
    rw [getElem?_append_length]
    simp [suf]
  have hstepBranch : evalYarvStep (.branchunless elseTarget) cc.length [vc] env =
      .inr (elseTarget, [], env) := by
    simp [evalYarvStep, hfalse]
  have hbranch := evalYarvLoop_step_inr extra (cc ++ suf) cc.length elseTarget
    [vc] [] env env (.branchunless elseTarget) hextraPos hgetBranch hstepBranch
  rw [hbranch]
  let prefixFalse := cc ++ [.branchunless elseTarget] ++ ct ++ [.jump exitTarget]
  have hprogFalse : cc ++ suf = prefixFalse ++ ce ++ [.leave] := by
    simp [suf, restFalse, prefixFalse, List.append_assoc]
  have hpcFalse : elseTarget = prefixFalse.length := by
    simp [elseTarget, prefixFalse, ct, List.length_append]
    omega
  rw [hprogFalse, hpcFalse]
  let extra2 := extra - 1 - ce.length
  have hextra2 : extra - 1 = ce.length + extra2 := by omega
  rw [hextra2]
  rw [evalYarvLoop_append_straight prefixFalse ce [.leave] [] [ve] env extra2
    hceStraight hceExec]
  have hextra2Pos : 0 < extra2 := by omega
  have hExitLen : exitTarget = (prefixFalse ++ ce).length := by
    simp [exitTarget, elseTarget, prefixFalse, ct, ce, List.length_append]
    omega
  have hgetLeave : (prefixFalse ++ ce ++ [.leave])[exitTarget]? = some .leave := by
    rw [hExitLen, getElem?_append_length]
    simp
  have hstepLeave : evalYarvStep .leave exitTarget [ve] env = .inl (.returned ve) := rfl
  rw [← List.length_append, ← hExitLen]
  exact evalYarvLoop_step_inl extra2 (prefixFalse ++ ce ++ [.leave]) exitTarget
    [ve] env .leave (.returned ve) hextra2Pos hgetLeave hstepLeave

theorem compileHighIte_refines_evalHighExpr (c t e : HighExpr) (env : Nat → YarvVal)
    (vc vt ve : YarvVal) (fuel : Nat)
    (hc : evalHighExpr env c = some vc)
    (ht : evalHighExpr env t = some vt)
    (he : evalHighExpr env e = some ve)
    (hfuel : (compileHighExpr c).length + 1 +
      max (compileHighExpr t).length (compileHighExpr e).length + 2 ≤ fuel) :
    evalYarv fuel (compileHighIte c t e) env =
      .returned (if isTruthy vc then vt else ve) := by
  by_cases htruth : isTruthy vc = true
  · simp [htruth]
    apply compileHighIte_refines_evalHighExpr_true c t e env vc vt fuel hc htruth ht
    have hmax : (compileHighExpr t).length ≤
        max (compileHighExpr t).length (compileHighExpr e).length :=
      Nat.le_max_left _ _
    omega
  · have hfalse : isTruthy vc = false := by
      cases h : isTruthy vc <;> simp_all
    simp [hfalse]
    apply compileHighIte_refines_evalHighExpr_false c t e env vc ve fuel hc hfalse he
    have hmax : (compileHighExpr e).length ≤
        max (compileHighExpr t).length (compileHighExpr e).length :=
      Nat.le_max_right _ _
    omega

#print axioms compileHighExpr_refines_evalHighExpr
#print axioms compileHighIte_refines_evalHighExpr_true
#print axioms compileHighIte_refines_evalHighExpr_false
#print axioms compileHighIte_refines_evalHighExpr

/-- Raw operands for integer and Boolean expression blocks. Call tuples
    preserve method ID, VM flags and argument count in their original order. -/
inductive ExpressionInsn where
  | getlocal_WC_0 (slot : Nat)
  | putobject (value : YarvVal)
  | putobject_INT2FIX_0_
  | putobject_INT2FIX_1_
  | send (opcode : String) (calls : List (String × Nat × Nat))
  | leave

def decodeExpressionInsn (arity : Nat) : ExpressionInsn → Option YarvInstr
  | .getlocal_WC_0 slot =>
    if 3 ≤ slot ∧ slot ≤ arity + 2 then some (.getlocal (arity + 2 - slot)) else none
  | .putobject (.int v) => some (.putobject (.int v))
  | .putobject (.bool b) => some (.putobject (.bool b))
  | .putobject _ => none
  | .putobject_INT2FIX_0_ => some (.putobject (.int 0))
  | .putobject_INT2FIX_1_ => some (.putobject (.int 1))
  | .send "opt_plus" [("+",16,1)] => some .opt_plus
  | .send "opt_minus" [("-",16,1)] => some .opt_minus
  | .send "opt_div" [("/",16,1)] => some .opt_div
  | .send "opt_mod" [("%",16,1)] => some .opt_mod
  | .send "opt_mult" [("*",16,1)] => some .opt_mult
  | .send "opt_lt" [("<",16,1)] => some .opt_lt
  | .send "opt_le" [("<=",16,1)] => some .opt_le
  | .send "opt_gt" [(">",16,1)] => some .opt_gt
  | .send "opt_ge" [(">=",16,1)] => some .opt_ge
  | .send "opt_eq" [("==",16,1)] => some .opt_eq
  | .send "opt_neq" [("==",16,1),("!=",16,1)] => some .opt_neq
  | .send "opt_not" [("!",16,0)] => some .opt_not
  | .send _ _ => none
  | .leave => some .leave

/-- Bind the source expression to an independently imported program, including
    its final return, before applying the expression compiler simulation. -/
theorem importedExpression_returns (e : HighExpr) (prog : List YarvInstr)
    (same : prog = compileHighExpr e ++ [.leave]) (env : Nat → YarvVal)
    (v : YarvVal) (defined : evalHighExpr env e = some v) :
    evalYarv prog.length prog env = .returned v := by
  subst prog
  have h := evalYarvLoop_append_straight [] (compileHighExpr e) [.leave] [] [v] env 1
    (compileHighExpr_all_straight e) (compileHighExpr_refines_evalHighExpr e env [] v defined)
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at h
  simp only [evalYarv, List.length_append, List.length_cons, List.length_nil]
  rw [h, evalYarvLoop, getElem?_append_length]
  rfl

theorem floorModuloSpec (x y : Int) :
    y * x.fdiv y + x.fmod y = x ∧
    (0 < y → 0 ≤ x.fmod y ∧ x.fmod y < y) ∧
    (y < 0 → y < x.fmod y ∧ x.fmod y ≤ 0) := by
  refine ⟨Int.mul_fdiv_add_fmod x y,fun h => ⟨Int.fmod_nonneg_of_pos x h, Int.fmod_lt_of_pos x h⟩,?_⟩
  intro neg
  have pos : 0 < -y := by omega
  have lo := Int.fmod_nonneg_of_pos (-x) pos
  have hi := Int.fmod_lt_of_pos (-x) pos
  rw [Int.neg_fmod_neg] at lo hi
  omega

theorem floorDivisionBounds (x y : Int) :
    let q := Int.fdiv x y
    (0 < y → y*q ≤ x ∧ x < y*(q+1)) ∧
    (y < 0 → y*(q+1) < x ∧ x ≤ y*q) := by
  intro q
  obtain ⟨eq,positive,negative⟩ := floorModuloSpec x y
  change y*q + x.fmod y = x at eq
  rw [Int.mul_add, Int.mul_one]
  constructor
  · intro pos
    have := positive pos
    omega
  · intro neg
    have := negative neg
    omega

theorem divisionOutcome (a b : HighExpr) (env : Nat → YarvVal) (x y : Int)
    (ha : evalHighExpr env a = some (.int x)) (hb : evalHighExpr env b = some (.int y))
    (prog : List YarvInstr) (same : prog = compileHighExpr (.floorDiv a b) ++ [.leave]) :
    evalYarv prog.length prog env =
      if y = 0 then .raised "ZeroDivisionError" else .returned (.int (Int.fdiv x y)) := by
  by_cases zero : y = 0
  · subst y
    subst prog
    let ops := compileHighExpr a ++ compileHighExpr b
    have run : execStraight ops [] env = some [.int 0,.int x] := by
      unfold ops
      rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a),
          compileHighExpr_refines_evalHighExpr a env [] _ ha]
      exact compileHighExpr_refines_evalHighExpr b env [.int x] _ hb
    have straight : ∀ i ∈ ops, instrIsStraight i = true := by
      intro i hi
      rcases List.mem_append.mp hi with l | r
      · exact compileHighExpr_all_straight a i l
      · exact compileHighExpr_all_straight b i r
    have h := evalYarvLoop_append_straight [] ops [.opt_div,.leave] [] _ env 2 straight run
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at h
    rw [compileHighExpr, List.append_assoc]
    change evalYarv (ops ++ [YarvInstr.opt_div,.leave]).length (ops ++ [.opt_div,.leave]) env = _
    simp only [evalYarv, List.length_append, List.length_cons, List.length_nil]
    rw [h, evalYarvLoop, getElem?_append_length]
    rfl
  · rw [ite_eq_right zero]
    apply importedExpression_returns _ _ same
    simp [evalHighExpr, ha, hb, zero]

/-- Source decisions with straight-line tests and result expressions. -/
inductive ProcValue where
  | atom (e : HighExpr)
  | short (onTrue : Bool) (left right : ProcValue)

def ProcValue.eval (env : Nat → YarvVal) : ProcValue → Option YarvVal
  | .atom e => evalHighExpr env e
  | .short flag a b => do
    let x ← a.eval env
    if isTruthy x = flag then some x else b.eval env

def shortBranch (flag : Bool) (target : Nat) : YarvInstr :=
  if flag then .branchif target else .branchunless target

def ProcValue.lower : ProcValue → Nat → List YarvInstr
  | .atom e, _ => compileHighExpr e
  | .short flag a b, pc =>
    let l := a.lower pc
    let next := pc + l.length + 3
    let r := b.lower next
    l ++ [.dup, shortBranch flag (next + r.length), .pop] ++ r


inductive ProcTree where
  | storeReturn (idx : Nat) (e : ProcValue)
  | bind (idx : Nat) (e : ProcValue) (body : ProcTree)
  | leaf (e : ProcValue)
  | choose (c : ProcValue) (yes no : ProcTree)

def ProcTree.denote (env : Nat → YarvVal) : ProcTree → Option YarvVal
  | .storeReturn _ e => e.eval env
  | .bind idx e body => do
    let x ← e.eval env
    body.denote (updateLocal env idx x)
  | .leaf e => e.eval env
  | .choose c t e => do
    let v ← c.eval env
    if isTruthy v then t.denote env else e.denote env

/-- A forward path needs at most one step per remaining instruction. -/
def AtPC (prog : List YarvInstr) (env : Nat → YarvVal) (pc : Nat)
    (stack : List YarvVal) (v : YarvVal) : Prop :=
  ∀ fuel, prog.length ≤ pc + fuel → evalYarvLoop fuel prog pc stack env = .returned v

def ReturnsAt (prog : List YarvInstr) (env : Nat → YarvVal) (pc : Nat) (t : ProcTree) :=
  ∃ v, t.denote env = some v ∧ AtPC prog env pc [] v

namespace AtPC
variable {prog : List YarvInstr} {env : Nat → YarvVal} {pc target : Nat}
    {stack : List YarvVal} {v : YarvVal}

theorem leave (op : prog[pc]? = some .leave) : AtPC prog env pc [v] v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  exact evalYarvLoop_step_inl _ _ _ _ _ _ _ (by omega) op rfl

theorem forward (op : prog[pc]? = some (.jump target)) (lt : pc < target)
    (next : AtPC prog env target stack v) : AtPC prog env pc stack v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc target stack stack env env _ (by omega) op rfl]
  exact next _ (by omega)

theorem straight (e : HighExpr) (x : YarvVal)
    (part : prog = prog.take pc ++ compileHighExpr e ++ prog.drop (pc + (compileHighExpr e).length))
    (valid : pc ≤ prog.length)
    (value : evalHighExpr env e = some x)
    (next : AtPC prog env (pc + (compileHighExpr e).length) [x] v) :
    AtPC prog env pc [] v := by
  let xs := compileHighExpr e
  let pre := prog.take pc
  let suf := prog.drop (pc + xs.length)
  have len : pre.length = pc := by simp [pre, Nat.min_eq_left valid]
  have size := congrArg List.length part
  simp only [List.length_append, List.length_take, Nat.min_eq_left valid] at size
  intro fuel h
  obtain ⟨extra, rfl⟩ : ∃ m, fuel = xs.length + m := ⟨fuel - xs.length, by unfold xs; omega⟩
  have step := evalYarvLoop_append_straight pre xs suf [] [x] env extra
    (compileHighExpr_all_straight e) (compileHighExpr_refines_evalHighExpr e env [] x value)
  have eq : pre ++ xs ++ suf = prog := part.symm
  rw [eq, len] at step
  rw [step]
  exact next _ (by unfold xs at h; omega)

def ValueAt (prog : List YarvInstr) (env : Nat → YarvVal) (pc stop : Nat) (e : ProcValue) :=
  ∃ x, e.eval env = some x ∧ ∀ v, AtPC prog env stop [x] v → AtPC prog env pc [] v

theorem atom (e : HighExpr)
    (part : prog = prog.take pc ++ compileHighExpr e ++ prog.drop (pc + (compileHighExpr e).length))
    (valid : pc ≤ prog.length)
    (defined : ∃ x, evalHighExpr env e = some x) :
    ValueAt prog env pc (pc + (compileHighExpr e).length) (.atom e) := by
  obtain ⟨x,hx⟩ := defined
  exact ⟨x,hx,fun _ => straight e x part valid hx⟩

theorem short (flag : Bool) {a b : ProcValue} (mid stop : Nat)
    (left : ValueAt prog env pc mid a)
    (dupOp : prog[mid]? = some .dup)
    (op : prog[mid+1]? = some (shortBranch flag stop))
    (popOp : prog[mid+2]? = some .pop)
    (lt : mid+1 < stop)
    (right : ValueAt prog env (mid+3) stop b) :
    ValueAt prog env pc stop (.short flag a b) := by
  obtain ⟨x,hx,l⟩ := left
  obtain ⟨y,hy,r⟩ := right
  obtain ⟨hp,_⟩ := List.getElem?_eq_some_iff.mp popOp
  by_cases hit : isTruthy x = flag
  · refine ⟨x,by simp [ProcValue.eval,hx,hit],fun v done => l v ?_⟩
    intro fuel h
    rw [evalYarvLoop_step_inr fuel prog mid (mid+1) [x] [x,x] env env _ (by omega) dupOp rfl]
    rw [evalYarvLoop_step_inr _ prog (mid+1) stop [x,x] [x] env env _ (by omega) op
      (by cases flag <;> simp [shortBranch,evalYarvStep,hit])]
    exact done _ (by omega)
  · refine ⟨y,by simp [ProcValue.eval,hx,hit,hy],fun v done => l v ?_⟩
    intro fuel h
    rw [evalYarvLoop_step_inr fuel prog mid (mid+1) [x] [x,x] env env _ (by omega) dupOp rfl]
    rw [evalYarvLoop_step_inr _ prog (mid+1) (mid+2) [x,x] [x] env env _ (by omega) op
      (by cases flag <;> cases hx' : isTruthy x <;> simp [shortBranch,evalYarvStep,hx'] <;> simp [hx'] at hit)]
    rw [evalYarvLoop_step_inr _ prog (mid+2) (mid+3) [x] [] env env _ (by omega) popOp rfl]
    exact r v done _ (by omega)


theorem leaf (e : ProcValue) (stop : Nat)
    (val : ValueAt prog env pc stop e)
    (done : ∀ x, AtPC prog env stop [x] x) :
    ReturnsAt prog env pc (.leaf e) := by
  obtain ⟨x,hx,l⟩ := val
  exact ⟨x,hx,l x (done x)⟩

theorem choose (c : ProcValue) {yes no : ProcTree} (branch left right : Nat)
    (val : ValueAt prog env pc branch c)
    (op : prog[branch]? = some (.branchunless right))
    (jump : prog[branch+1]? = some (.jump left))
    (lt : branch + 1 < left) (rt : branch < right)
    (t : ReturnsAt prog env left yes) (e : ReturnsAt prog env right no) :
    ReturnsAt prog env pc (.choose c yes no) := by
  obtain ⟨x,hx,l⟩ := val
  obtain ⟨y,hy,ty⟩ := t
  obtain ⟨z,hz,tz⟩ := e
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  cases b : isTruthy x with
  | true =>
    refine ⟨y, by simp [ProcTree.denote,hx,b,hy], l _ ?_⟩
    intro fuel h
    rw [evalYarvLoop_step_inr fuel prog branch (branch+1) [x] [] env env _ (by omega) op
      (by simp [evalYarvStep,b])]
    exact forward jump lt ty _ (by omega)
  | false =>
    refine ⟨z, by simp [ProcTree.denote,hx,b,hz], l _ ?_⟩
    intro fuel h
    rw [evalYarvLoop_step_inr fuel prog branch right [x] [] env env _ (by omega) op
      (by simp [evalYarvStep,b])]
    exact tz _ (by omega)
theorem bind (idx : Nat) (e : ProcValue) {body : ProcTree} (stop : Nat)
    (val : ValueAt prog env pc stop e)
    (op : prog[stop]? = some (.setlocal idx))
    (next : ReturnsAt prog (updateLocal env idx ((e.eval env).getD (.int 0))) (stop+1) body) :
    ReturnsAt prog env pc (.bind idx e body) := by
  obtain ⟨x,hx,l⟩ := val
  rw [hx, Option.getD_some] at next
  obtain ⟨v,hv,done⟩ := next
  refine ⟨v, by simp [ProcTree.denote,hx,hv], l v ?_⟩
  obtain ⟨hp,_⟩ := List.getElem?_eq_some_iff.mp op
  intro fuel h
  rw [evalYarvLoop_step_inr fuel prog stop (stop+1) [x] [] env (updateLocal env idx x) _ (by omega) op rfl]
  exact done _ (by omega)

theorem storeReturn (idx : Nat) (e : ProcValue) (stop : Nat)
    (val : ValueAt prog env pc stop e)
    (dupOp : prog[stop]? = some .dup)
    (write : prog[stop+1]? = some (.setlocal idx))
    (done : ∀ x, AtPC prog (updateLocal env idx x) (stop+2) [x] x) :
    ReturnsAt prog env pc (.storeReturn idx e) := by
  obtain ⟨x,hx,run⟩ := val
  refine ⟨x,hx,run x ?_⟩
  obtain ⟨hp,_⟩ := List.getElem?_eq_some_iff.mp write
  intro fuel h
  rw [evalYarvLoop_step_inr fuel prog stop (stop+1) [x] [x,x] env env _ (by omega) dupOp rfl]
  rw [evalYarvLoop_step_inr _ prog (stop+1) (stop+2) [x,x] [x] env (updateLocal env idx x) _
    (by omega) write rfl]
  exact done x _ (by omega)

end AtPC



inductive ProcInsn where
  | raiseLiteral (message : List Nat)
  | getlocal_WC_1 (slot : Nat)
  | setlocal_WC_1 (slot : Nat)
  | setlocal_WC_0 (slot : Nat)
  | plain (i : ExpressionInsn)
  | mark (id : Nat)
  | nop | dup | pop | putnil | branchif (id : Nat)
  | branchunless (id : Nat)
  | jump (id : Nat)

def procLabels : List ProcInsn → Nat → List (Nat × Nat)
  | [], _ => []
  | .mark id :: rest, pc => (id,pc) :: procLabels rest pc
  | .nop :: rest, pc => procLabels rest pc
  | _ :: rest, pc => procLabels rest (pc+1)

def decodeProc (arity : Nat) (raw : List ProcInsn) : Option (List YarvInstr) := do
  let labels := procLabels raw 0
  guard (labels.map Prod.fst).Nodup
  let ops := raw.filter fun i => match i with
    | .mark _ | .nop => false
    | _ => true
  ops.mapM fun i => match i with
    | .setlocal_WC_0 slot =>
      if 3 ≤ slot ∧ slot ≤ arity + 2 then some (.setlocal (arity + 2 - slot)) else none
    | .plain x => decodeExpressionInsn arity x
    | .branchunless id => YarvInstr.branchunless <$> labels.lookup id
    | .jump id => YarvInstr.jump <$> labels.lookup id
    | .dup => some .dup
    | .branchif id => YarvInstr.branchif <$> labels.lookup id
    | .putnil => some (.putobject .nilVal)
    | .raiseLiteral msg => some (.raiseLiteral msg)
    | .pop => some .pop
    | _ => none

/-- Read-only captures precede block locals. Both frames number slots backwards
    from the end of their own local table. Writes cannot address a capture. -/
def flattenSlot (outer inner : Nat) : ProcInsn → Option ProcInsn
  | .setlocal_WC_1 _ => none
  | .getlocal_WC_1 s =>
    if 3 ≤ s ∧ s ≤ outer + 2 then some (.plain (.getlocal_WC_0 (s + inner))) else none
  | .plain (.getlocal_WC_0 s) =>
    if 3 ≤ s ∧ s ≤ inner + 2 then some (.plain (.getlocal_WC_0 s)) else none
  | .setlocal_WC_0 s =>
    if 3 ≤ s ∧ s ≤ inner + 2 then some (.setlocal_WC_0 s) else none
  | op => some op

def decodeClosure (outer inner : Nat) (raw : List ProcInsn) : Option (List YarvInstr) := do
  let flat ← raw.mapM (flattenSlot outer inner)
  decodeProc (outer + inner) flat

-- Only an explicitly writable segment can address the enclosing frame.
def writableSlot (outer inner : Nat) : ProcInsn → Option ProcInsn
  | .setlocal_WC_1 s =>
    if 3 ≤ s ∧ s ≤ outer + 2 then some (.setlocal_WC_0 (s + inner)) else none
  | op => flattenSlot outer inner op

def decodeWritableClosure (outer inner : Nat) (raw : List ProcInsn) : Option (List YarvInstr) := do
  let flat ← raw.mapM (writableSlot outer inner)
  decodeProc (outer + inner) flat

def projectParent (outer : Nat) (env : Nat → YarvVal) : Nat → YarvVal :=
  fun i => if i < outer then env i else .nilVal

theorem projectParent_update (outer idx : Nat) (env : Nat → YarvVal) (v : YarvVal) :
    projectParent outer (updateLocal env idx v) =
      if idx < outer then updateLocal (projectParent outer env) idx v
      else projectParent outer env := by
  funext i
  by_cases h : i = idx
  · subst i
    by_cases lt : idx < outer <;> simp [projectParent, updateLocal, lt]
  · by_cases lt : idx < outer <;> simp [projectParent, updateLocal, lt, h]

theorem parentStoreIndex (outer inner s : Nat) (lo : 3 ≤ s) (hi : s ≤ outer + 2) :
    decodeWritableClosure outer inner [.setlocal_WC_1 s] =
      some [.setlocal (outer + 2 - s)] := by
  have h : 3 ≤ s + inner ∧ s + inner ≤ outer + inner + 2 := by omega
  have eq : outer + inner + 2 - (s + inner) = outer + 2 - s := by omega
  simp [decodeWritableClosure, writableSlot, lo, hi, decodeProc, procLabels, h.1, h.2, eq, List.mapM_cons]
  rfl

theorem captureIndex (outer inner s : Nat) (lo : 3 ≤ s) (hi : s ≤ outer + 2) :
    (outer + inner + 2 - (s + inner)) = outer + 2 - s ∧
    outer + inner + 2 - (s + inner) < outer := by omega

theorem innerIndex (outer inner s : Nat) (lo : 3 ≤ s) (hi : s ≤ inner + 2) :
    outer + inner + 2 - s = outer + (inner + 2 - s) ∧
    outer ≤ outer + inner + 2 - s ∧ outer + inner + 2 - s < outer + inner := by omega

inductive ProcGuard where

  | atom (e : ProcValue)
  | both (a b : ProcGuard)
  | either (a b : ProcGuard)

def ProcGuard.expand (yes no : ProcTree) : ProcGuard -> ProcTree
  | .atom c => .choose c yes no
  | .both a b => a.expand (b.expand yes no) no
  | .either a b => a.expand yes (b.expand yes no)

def ProcGuard.width : ProcGuard -> Nat
  | .atom c => (c.lower 0).length + 2
  | .both a b | .either a b => a.width + b.width

def ProcGuard.lower : ProcGuard -> Nat -> Nat -> Nat -> List YarvInstr
  | .atom c, pc, t, f => c.lower pc ++ [.branchunless f, .jump t]
  | .both a b, pc, t, f =>
    let next := pc + a.width
    a.lower pc next f ++ b.lower next t f
  | .either a b, pc, t, f =>
    let next := pc + a.width
    a.lower pc t next ++ b.lower next t f

theorem ProcValue.lower_length (e : ProcValue) (pc : Nat) : (e.lower pc).length = (e.lower 0).length := by
  induction e generalizing pc <;> simp_all [lower]

theorem ProcGuard.lower_length (c : ProcGuard) (pc t f : Nat) :
    (c.lower pc t f).length = c.width := by
  induction c generalizing pc t f <;> simp_all [lower, width, ProcValue.lower_length]

inductive ProcPlan where
  | storeReturn (idx : Nat) (e : ProcValue)
  | bind (idx : Nat) (e : ProcValue) (body : ProcPlan)
  | leaf (e : ProcValue)
  | choose (c : ProcGuard) (yes no : ProcPlan)

def ProcPlan.expand : ProcPlan -> ProcTree
  | .storeReturn idx e => .storeReturn idx e
  | .bind idx e body => .bind idx e body.expand
  | .leaf e => .leaf e
  | .choose c yes no => c.expand yes.expand no.expand

/-- CRuby with peephole optimization disabled jumps to the true arm and
    leaves a dead pop between the jump over the alternative and its label. -/
def ProcPlan.lower : ProcPlan → Nat → List YarvInstr
  | .storeReturn idx e, pc => e.lower pc ++ [.dup, .setlocal idx]
  | .bind idx e body, pc =>
    let code := e.lower pc
    code ++ [.setlocal idx] ++ body.lower (pc + code.length + 1)
  | .leaf e, pc => e.lower pc
  | .choose c yes no, pc =>
    let left := pc + c.width
    let first := yes.lower left
    let right := left + first.length + 2
    let second := no.lower right
    c.lower pc left right ++ first ++
      [.jump (right + second.length), .pop] ++ second

end Rails.CrubyYarvSemantics
