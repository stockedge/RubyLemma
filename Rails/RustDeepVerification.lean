import Std

/-!
W240: Rust 1.96.1 Deep Verification Stack.

Formalizes and proves six core theorems for Rust 1.96.1 verification:
1. `ownership_use_after_move_and_mut_alias_rejected`:
   Affine ownership and borrow state machine (`PlaceState`: `owned`, `moved`,
   `sharedBorrowed n`, `mutBorrowed`). Moving an owned place transitions to
   `moved` and rejects subsequent reads/moves/borrows with `useAfterMove`
   (E0382); acquiring a mutable borrow while already `mutBorrowed` or
   `sharedBorrowed` fails with `mutAliasViolation` (E0499 / E0502); releasing
   a mutable borrow restores `owned` for sequential reuse.
2. `rust_i32_wrapping_overflow_vs_checked_add_exact`:
   Exact two's-complement 32-bit signed arithmetic: `wrappingAddI32 i32Max 1`
   wraps to `i32Min` (`-2147483648 < 0`) whereas `checkedAddI32 i32Max 1`
   returns `none`, `checkedDivI32` rejects division by zero and `i32Min / -1`,
   and `checkedAddI32` agrees with exact integer addition iff the sum stays in
   `[i32Min, i32Max]`.
3. `rust_option_result_exhaustive_match_sound`:
   Exhaustive `Option` / `RustResult` pattern matching and `?` early-return
   propagation (`tryBind`) never panic and preserve exact error/value
   semantics across all inputs.
4. `rust_arc_mutex_ordered_conservation_vs_deadlock_cycle`:
   `Arc<Mutex<Ledger>>` transfers conserve `acctA + acctB` across arbitrary
   transfer lists `ds`, strictly ordered lock plans prevent wait cycles, and
   the 2-thread inverted lock-order plan (`LockA -> LockB` vs `LockB -> LockA`)
   reaches a wait-cycle deadlock counterexample (`refuted`).
5. `rust_safe_slice_bounds_check_prevents_oob`:
   Checked slice indexing (`sliceGet`) and subslice range extraction
   (`sliceRange`) reject every out-of-bounds index or invalid range with
   `outOfBounds` and return the exact in-bounds element/subslice otherwise.
6. `rust_unsafe_raw_ptr_or_opaque_ffi_fails_closed`:
   Raw pointer dereference, opaque C-ABI FFI, or reliance on the `rustc`/LLVM
   compiler backend TCB fail closed to `RustVerifyVerdict.unknown` with
   `normativeApproved = false`.

Pure ASCII, total definitions, standard Lean kernel foundations only.
-/

namespace RustDeepVerification

/-! ## 1. Ownership and affine move/borrow model (E0382, E0499, E0502) -/

inductive PlaceState where
  | owned
  | moved
  | sharedBorrowed (n : Nat)
  | mutBorrowed
  deriving Repr, BEq, DecidableEq

inductive BorrowError where
  | useAfterMove
  | mutAliasViolation
  | moveWhileBorrowed
  | releaseWithoutBorrow
  deriving Repr, BEq, DecidableEq

def movePlace : PlaceState -> Except BorrowError PlaceState
  | PlaceState.owned => Except.ok PlaceState.moved
  | PlaceState.moved => Except.error BorrowError.useAfterMove
  | PlaceState.sharedBorrowed _ => Except.error BorrowError.moveWhileBorrowed
  | PlaceState.mutBorrowed => Except.error BorrowError.moveWhileBorrowed

def readPlace : PlaceState -> Except BorrowError PlaceState
  | PlaceState.owned => Except.ok PlaceState.owned
  | PlaceState.moved => Except.error BorrowError.useAfterMove
  | PlaceState.sharedBorrowed n => Except.ok (PlaceState.sharedBorrowed n)
  | PlaceState.mutBorrowed => Except.ok PlaceState.mutBorrowed

def acquireSharedBorrow : PlaceState -> Except BorrowError PlaceState
  | PlaceState.owned => Except.ok (PlaceState.sharedBorrowed 1)
  | PlaceState.sharedBorrowed n => Except.ok (PlaceState.sharedBorrowed (n + 1))
  | PlaceState.moved => Except.error BorrowError.useAfterMove
  | PlaceState.mutBorrowed => Except.error BorrowError.mutAliasViolation

def acquireMutBorrow : PlaceState -> Except BorrowError PlaceState
  | PlaceState.owned => Except.ok PlaceState.mutBorrowed
  | PlaceState.moved => Except.error BorrowError.useAfterMove
  | PlaceState.sharedBorrowed _ => Except.error BorrowError.mutAliasViolation
  | PlaceState.mutBorrowed => Except.error BorrowError.mutAliasViolation

def releaseMutBorrow : PlaceState -> Except BorrowError PlaceState
  | PlaceState.mutBorrowed => Except.ok PlaceState.owned
  | _ => Except.error BorrowError.releaseWithoutBorrow

def releaseSharedBorrow : PlaceState -> Except BorrowError PlaceState
  | PlaceState.sharedBorrowed 0 => Except.ok PlaceState.owned
  | PlaceState.sharedBorrowed 1 => Except.ok PlaceState.owned
  | PlaceState.sharedBorrowed (n + 2) => Except.ok (PlaceState.sharedBorrowed (n + 1))
  | _ => Except.error BorrowError.releaseWithoutBorrow

inductive BorrowOp where
  | doMove
  | doRead
  | doSharedBorrow
  | doMutBorrow
  | doReleaseShared
  | doReleaseMut
  deriving Repr, BEq, DecidableEq

def stepBorrowOp (op : BorrowOp) (st : PlaceState) : Except BorrowError PlaceState :=
  match op with
  | BorrowOp.doMove => movePlace st
  | BorrowOp.doRead => readPlace st
  | BorrowOp.doSharedBorrow => acquireSharedBorrow st
  | BorrowOp.doMutBorrow => acquireMutBorrow st
  | BorrowOp.doReleaseShared => releaseSharedBorrow st
  | BorrowOp.doReleaseMut => releaseMutBorrow st

def runBorrowProgram : PlaceState -> List BorrowOp -> Except BorrowError PlaceState
  | st, [] => Except.ok st
  | st, op :: rest =>
      match stepBorrowOp op st with
      | Except.ok st' => runBorrowProgram st' rest
      | Except.error e => Except.error e

/-- Theorem 1: Moving an owned place transitions to `moved`, rejecting any
subsequent read/move/borrow with `useAfterMove` (E0382); acquiring a mutable
borrow while `mutBorrowed` or `sharedBorrowed` fails with `mutAliasViolation`
(E0499 / E0502); sequential non-overlapping mutable borrows succeed. -/
theorem ownership_use_after_move_and_mut_alias_rejected :
    movePlace PlaceState.owned = Except.ok PlaceState.moved /\
    readPlace PlaceState.moved = Except.error BorrowError.useAfterMove /\
    movePlace PlaceState.moved = Except.error BorrowError.useAfterMove /\
    acquireSharedBorrow PlaceState.moved = Except.error BorrowError.useAfterMove /\
    acquireMutBorrow PlaceState.moved = Except.error BorrowError.useAfterMove /\
    runBorrowProgram PlaceState.owned [BorrowOp.doMove, BorrowOp.doRead] =
      Except.error BorrowError.useAfterMove /\
    runBorrowProgram PlaceState.owned [BorrowOp.doMutBorrow, BorrowOp.doMutBorrow] =
      Except.error BorrowError.mutAliasViolation /\
    (forall n : Nat,
      acquireMutBorrow (PlaceState.sharedBorrowed n) =
        Except.error BorrowError.mutAliasViolation) /\
    acquireSharedBorrow PlaceState.mutBorrowed =
      Except.error BorrowError.mutAliasViolation /\
    runBorrowProgram PlaceState.owned
      [BorrowOp.doMutBorrow, BorrowOp.doReleaseMut, BorrowOp.doMutBorrow, BorrowOp.doReleaseMut] =
      Except.ok PlaceState.owned := by
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro (fun _ => rfl) ?_
  refine And.intro rfl ?_
  rfl

/-! ## 2. Exact `i32` two's-complement arithmetic (`wrapping_add` vs `checked_add`) -/

def i32Min : Int := -2147483648
def i32Max : Int := 2147483647
def i32Mod : Int := 4294967296

def inI32Range (n : Int) : Bool :=
  decide (i32Min <= n) && decide (n <= i32Max)

/-- Rust `a.wrapping_add(b)` on 32-bit signed `i32`. -/
def wrappingAddI32 (a b : Int) : Int :=
  ((a + b - i32Min) % i32Mod) + i32Min

/-- Rust `a.checked_add(b)` on 32-bit signed `i32`. -/
def checkedAddI32 (a b : Int) : Option Int :=
  if inI32Range (a + b) then some (a + b) else none

/-- Rust `a.checked_sub(b)` on 32-bit signed `i32`. -/
def checkedSubI32 (a b : Int) : Option Int :=
  if inI32Range (a - b) then some (a - b) else none

/-- Rust `a.checked_div(b)` on 32-bit signed `i32`: returns `none` on
zero divisor or `i32::MIN / -1` overflow, otherwise truncated-toward-zero quotient. -/
def checkedDivI32 (a b : Int) : Option Int :=
  if b == 0 || (a == i32Min && b == -1) then
    none
  else if inI32Range (Int.tdiv a b) then
    some (Int.tdiv a b)
  else
    none

theorem wrappingAddI32_bounds (a b : Int) :
    i32Min <= wrappingAddI32 a b /\ wrappingAddI32 a b <= i32Max := by
  unfold wrappingAddI32 i32Min i32Max i32Mod
  have h0 : 0 <= (a + b - -2147483648) % 4294967296 :=
    Int.emod_nonneg (a + b - -2147483648) (by decide)
  have h1 : (a + b - -2147483648) % 4294967296 < 4294967296 :=
    Int.emod_lt_of_pos (a + b - -2147483648) (by decide)
  omega

theorem wrappingAddI32_of_inRange (a b : Int)
    (hlo : i32Min <= a + b) (hhi : a + b <= i32Max) :
    wrappingAddI32 a b = a + b := by
  unfold wrappingAddI32 i32Min i32Max i32Mod at *
  have h0 : 0 <= a + b - -2147483648 := by omega
  have h1 : a + b - -2147483648 < 4294967296 := by omega
  have hm : (a + b - -2147483648) % 4294967296 = a + b - -2147483648 :=
    Int.emod_eq_of_lt h0 h1
  omega

/-- Theorem 2: Concrete `i32` wraparound overflow witness
(`wrappingAddI32 i32Max 1 = -2147483648` vs `checkedAddI32 i32Max 1 = none`),
checked division-by-zero rejection, and universal soundness of `checkedAddI32`
and `wrappingAddI32`. -/
theorem rust_i32_wrapping_overflow_vs_checked_add_exact :
    wrappingAddI32 i32Max 1 = -2147483648 /\
    wrappingAddI32 i32Max 1 < 0 /\
    checkedAddI32 i32Max 1 = none /\
    checkedDivI32 10 0 = none /\
    checkedDivI32 i32Min (-1) = none /\
    (forall a b : Int,
      i32Min <= wrappingAddI32 a b /\ wrappingAddI32 a b <= i32Max) /\
    (forall a b : Int,
      (a + b < i32Min \/ a + b > i32Max) ->
      checkedAddI32 a b = none) /\
    (forall a b : Int,
      (i32Min <= a + b /\ a + b <= i32Max) ->
      checkedAddI32 a b = some (a + b) /\ wrappingAddI32 a b = a + b) /\
    (forall a : Int, checkedDivI32 a 0 = none) := by
  refine And.intro (by decide) ?_
  refine And.intro (by decide) ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro wrappingAddI32_bounds ?_
  constructor
  case left =>
    intro a b hout
    unfold checkedAddI32 inI32Range
    cases hout with
    | inl hlt =>
        have hf : decide (i32Min <= a + b) = false :=
          decide_eq_false (by omega)
        simp only [hf, Bool.false_and, Bool.false_eq_true, ite_false]
    | inr hgt =>
        have hf : decide (a + b <= i32Max) = false :=
          decide_eq_false (by omega)
        simp only [hf, Bool.and_false, Bool.false_eq_true, ite_false]
  case right =>
    constructor
    case left =>
      intro a b hin
      constructor
      case left =>
        unfold checkedAddI32 inI32Range
        have h1 : decide (i32Min <= a + b) = true := decide_eq_true hin.1
        have h2 : decide (a + b <= i32Max) = true := decide_eq_true hin.2
        simp only [h1, h2, Bool.and_self, ite_true]
      case right =>
        exact wrappingAddI32_of_inRange a b hin.1 hin.2
    case right =>
      intro a
      simp [checkedDivI32]

/-! ## 3. Exhaustive `Option` / `Result` pattern matching & `?` propagation -/

inductive RustResult (T E : Type) where
  | ok (val : T)
  | err (errVal : E)
  deriving Repr, BEq, DecidableEq

/-- Rust `?` early-return bind on `Result<A, E>`. -/
def tryBind {A B E : Type} (r : RustResult A E) (f : A -> RustResult B E) :
    RustResult B E :=
  match r with
  | RustResult.ok v => f v
  | RustResult.err e => RustResult.err e

/-- Rust `Option::ok_or` conversion into `Result<Int, String>`. -/
def optionOkOr (opt : Option Int) (errMsg : String) : RustResult Int String :=
  match opt with
  | some v => RustResult.ok v
  | none => RustResult.err errMsg

/-- Exhaustive `match` + `?` pipeline: unwraps two `Option Int` operands and
performs checked `i32` addition, returning `RustResult Int String` without
ever panicking. -/
def matchOptionCheckedAdd (oa ob : Option Int) : RustResult Int String :=
  tryBind (optionOkOr oa "missing_lhs") fun a =>
    tryBind (optionOkOr ob "missing_rhs") fun b =>
      match checkedAddI32 a b with
      | some s => RustResult.ok s
      | none => RustResult.err "i32_overflow"

/-- Exhaustive `match` handling a `RustResult Int String` by extracting an
explicit status code and value. -/
def renderMatchResult (r : RustResult Int String) : Bool :=
  match r with
  | RustResult.ok _ => true
  | RustResult.err _ => false

/-- Theorem 3: `?` propagation short-circuits on `Err`, forwards `Ok`, and
exhaustive `Option`/`Result` matching over `checkedAddI32` is total and exact
for all inputs. -/
theorem rust_option_result_exhaustive_match_sound :
    (forall {A B E : Type} (e : E) (f : A -> RustResult B E),
      tryBind (RustResult.err e) f = RustResult.err e) /\
    (forall {A B E : Type} (v : A) (f : A -> RustResult B E),
      tryBind (RustResult.ok v) f = f v) /\
    (forall ob : Option Int,
      matchOptionCheckedAdd none ob = RustResult.err "missing_lhs") /\
    (forall a : Int,
      matchOptionCheckedAdd (some a) none = RustResult.err "missing_rhs") /\
    (forall a b : Int,
      inI32Range (a + b) = true ->
      matchOptionCheckedAdd (some a) (some b) = RustResult.ok (a + b) /\
      renderMatchResult (matchOptionCheckedAdd (some a) (some b)) = true) /\
    (forall a b : Int,
      inI32Range (a + b) = false ->
      matchOptionCheckedAdd (some a) (some b) = RustResult.err "i32_overflow" /\
      renderMatchResult (matchOptionCheckedAdd (some a) (some b)) = false) /\
    matchOptionCheckedAdd (some 40) (some 2) = RustResult.ok 42 /\
    matchOptionCheckedAdd (some i32Max) (some 1) = RustResult.err "i32_overflow" := by
  refine And.intro (fun _ _ => rfl) ?_
  refine And.intro (fun _ _ => rfl) ?_
  refine And.intro (fun _ => rfl) ?_
  refine And.intro (fun _ => rfl) ?_
  constructor
  case left =>
    intro a b hin
    simp [matchOptionCheckedAdd, optionOkOr, tryBind, checkedAddI32, hin, renderMatchResult]
  case right =>
    constructor
    case left =>
      intro a b hout
      simp [matchOptionCheckedAdd, optionOkOr, tryBind, checkedAddI32, hout, renderMatchResult]
    case right =>
      exact And.intro rfl rfl

/-! ## 4. `Arc<Mutex<Ledger>>` ordered conservation vs 2-thread deadlock cycle -/

structure MutexLedger where
  acctA : Int
  acctB : Int
  deriving Repr, BEq, DecidableEq

def ledgerSum (l : MutexLedger) : Int :=
  l.acctA + l.acctB

def transferStep (l : MutexLedger) (delta : Int) : MutexLedger :=
  { acctA := l.acctA - delta, acctB := l.acctB + delta }

def applyTransfers : MutexLedger -> List Int -> MutexLedger
  | l, [] => l
  | l, d :: ds => applyTransfers (transferStep l d) ds

private theorem applyTransfers_conserves_sum (ds : List Int) (l : MutexLedger) :
    ledgerSum (applyTransfers l ds) = ledgerSum l := by
  induction ds generalizing l with
  | nil => rfl
  | cons d rest ih =>
      simp only [applyTransfers]
      rw [ih (transferStep l d)]
      dsimp only [ledgerSum, transferStep]
      omega

structure RustLockPlan where
  t1First : Nat
  t1Second : Nat
  t2First : Nat
  t2Second : Nat
  deriving Repr, BEq, DecidableEq

structure MutexWaitState where
  t1Holds : Option Nat
  t1Waits : Option Nat
  t2Holds : Option Nat
  t2Waits : Option Nat
  deriving Repr, BEq, DecidableEq

def reachMutexContention (plan : RustLockPlan) : MutexWaitState :=
  if plan.t1First != plan.t2First then
    { t1Holds := some plan.t1First,
      t1Waits := some plan.t1Second,
      t2Holds := some plan.t2First,
      t2Waits := some plan.t2Second }
  else
    { t1Holds := some plan.t1First,
      t1Waits := none,
      t2Holds := none,
      t2Waits := some plan.t2First }

def hasMutexWaitCycle (ws : MutexWaitState) : Bool :=
  match ws.t1Holds, ws.t1Waits, ws.t2Holds, ws.t2Waits with
  | some h1, some w1, some h2, some w2 => (w1 == h2) && (w2 == h1)
  | _, _, _, _ => false

inductive MutexLockVerdict where
  | safe
  | refuted
  deriving Repr, BEq, DecidableEq

def classifyMutexLockPlan (plan : RustLockPlan) : MutexLockVerdict :=
  if hasMutexWaitCycle (reachMutexContention plan) then
    MutexLockVerdict.refuted
  else
    MutexLockVerdict.safe

def strictlyOrderedLocks (plan : RustLockPlan) : Prop :=
  plan.t1First < plan.t1Second /\ plan.t2First < plan.t2Second

def invertedLockCyclePlan : RustLockPlan :=
  { t1First := 0, t1Second := 1, t2First := 1, t2Second := 0 }

/-- Theorem 4: `Arc<Mutex<Ledger>>` transfers conserve `acctA + acctB` across
any sequence of transfers; strictly ordered lock plans prevent wait cycles;
inverted 2-thread locking (`LockA -> LockB` vs `LockB -> LockA`) reaches a
deadlock wait-cycle counterexample (`refuted`). -/
theorem rust_arc_mutex_ordered_conservation_vs_deadlock_cycle :
    (forall (l : MutexLedger) (ds : List Int),
      ledgerSum (applyTransfers l ds) = ledgerSum l) /\
    (forall plan : RustLockPlan,
      strictlyOrderedLocks plan ->
      hasMutexWaitCycle (reachMutexContention plan) = false /\
      classifyMutexLockPlan plan = MutexLockVerdict.safe) /\
    hasMutexWaitCycle (reachMutexContention invertedLockCyclePlan) = true /\
    classifyMutexLockPlan invertedLockCyclePlan = MutexLockVerdict.refuted := by
  refine And.intro (fun l ds => applyTransfers_conserves_sum ds l) ?_
  constructor
  case left =>
    intro plan hord
    have hcycle : hasMutexWaitCycle (reachMutexContention plan) = false := by
      unfold reachMutexContention
      cases hne : (plan.t1First != plan.t2First) with
      | false => simp [hasMutexWaitCycle]
      | true =>
          simp only [ite_true, hasMutexWaitCycle]
          cases h1 : (plan.t1Second == plan.t2First) with
          | false => simp
          | true =>
              cases h2 : (plan.t2Second == plan.t1First) with
              | false => simp
              | true =>
                  have eq1 : plan.t1Second = plan.t2First := beq_iff_eq.mp h1
                  have eq2 : plan.t2Second = plan.t1First := beq_iff_eq.mp h2
                  have lt1 : plan.t1First < plan.t1Second := hord.1
                  have lt2 : plan.t2First < plan.t2Second := hord.2
                  omega
    refine And.intro hcycle ?_
    unfold classifyMutexLockPlan
    simp [hcycle]
  case right =>
    exact And.intro (by decide) (by decide)

/-! ## 5. Safe slice bounds checking prevents out-of-bounds access -/

inductive SliceAccessResult (T : Type) where
  | ok (val : T)
  | outOfBounds
  deriving Repr, BEq, DecidableEq

/-- Rust `slice.get(idx)` bounds-checked element access. -/
def sliceGet {T : Type} (xs : List T) (idx : Nat) : SliceAccessResult T :=
  match xs[idx]? with
  | some v => SliceAccessResult.ok v
  | none => SliceAccessResult.outOfBounds

/-- Rust `slice.get(startIdx..endIdx)` bounds-checked subslice access. -/
def sliceRange {T : Type} (xs : List T) (startIdx endIdx : Nat) :
    SliceAccessResult (List T) :=
  if startIdx <= endIdx && endIdx <= xs.length then
    SliceAccessResult.ok ((xs.drop startIdx).take (endIdx - startIdx))
  else
    SliceAccessResult.outOfBounds

/-- Theorem 5: Checked Rust slice indexing (`sliceGet`) and range slicing
(`sliceRange`) reject every out-of-bounds index or malformed range with
`outOfBounds`, and return the exact in-bounds element or length-preserving
subslice otherwise. -/
theorem rust_safe_slice_bounds_check_prevents_oob {T : Type} (xs : List T) :
    (forall idx : Nat,
      idx >= xs.length ->
      sliceGet xs idx = SliceAccessResult.outOfBounds) /\
    (forall idx : Nat,
      (h : idx < xs.length) ->
      sliceGet xs idx = SliceAccessResult.ok xs[idx]) /\
    (forall startIdx endIdx : Nat,
      (startIdx > endIdx \/ endIdx > xs.length) ->
      sliceRange xs startIdx endIdx = SliceAccessResult.outOfBounds) /\
    (forall startIdx endIdx : Nat,
      startIdx <= endIdx ->
      endIdx <= xs.length ->
      exists sub : List T,
        sliceRange xs startIdx endIdx = SliceAccessResult.ok sub /\
        sub.length = endIdx - startIdx) := by
  constructor
  case left =>
    intro idx hge
    unfold sliceGet
    rw [List.getElem?_eq_none hge]
  case right =>
    constructor
    case left =>
      intro idx hlt
      unfold sliceGet
      rw [List.getElem?_eq_getElem hlt]
    case right =>
      constructor
      case left =>
        intro startIdx endIdx hbad
        unfold sliceRange
        cases hbad with
        | inl hgt =>
            have hf : decide (startIdx <= endIdx) = false :=
              decide_eq_false (by omega)
            simp only [hf, Bool.false_and, Bool.false_eq_true, ite_false]
        | inr hlen =>
            have hf : decide (endIdx <= xs.length) = false :=
              decide_eq_false (by omega)
            simp only [hf, Bool.and_false, Bool.false_eq_true, ite_false]
      case right =>
        intro startIdx endIdx hle hbound
        unfold sliceRange
        have h1 : decide (startIdx <= endIdx) = true := decide_eq_true hle
        have h2 : decide (endIdx <= xs.length) = true := decide_eq_true hbound
        simp only [h1, h2, Bool.and_self, ite_true]
        refine Exists.intro ((xs.drop startIdx).take (endIdx - startIdx)) ?_
        refine And.intro rfl ?_
        rw [List.length_take, List.length_drop]
        omega

/-! ## 6. Fail-closed `unknown` for raw pointer deref, opaque FFI, and compiler TCB -/

inductive RustVerifyVerdict where
  | checked
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

structure RustScopeQuery where
  hasRawPtrDeref : Bool
  hasOpaqueCAbiFfi : Bool
  requiresCompilerBackendTcb : Bool
  deriving Repr, BEq, DecidableEq

structure RustVerificationDecision where
  verdict : RustVerifyVerdict
  normativeApproved : Bool
  deriving Repr, BEq, DecidableEq

def classifyRustScope (q : RustScopeQuery) : RustVerificationDecision :=
  if q.hasRawPtrDeref || q.hasOpaqueCAbiFfi || q.requiresCompilerBackendTcb then
    { verdict := RustVerifyVerdict.unknown, normativeApproved := false }
  else
    { verdict := RustVerifyVerdict.checked, normativeApproved := false }

/-- Theorem 6: Raw pointer dereference (`*const T` / `*mut T`), opaque C-ABI
FFI declarations, or reliance on the `rustc`/LLVM compiler backend TCB fail
closed to `RustVerifyVerdict.unknown` with `normativeApproved = false`. -/
theorem rust_unsafe_raw_ptr_or_opaque_ffi_fails_closed (q : RustScopeQuery)
    (h : q.hasRawPtrDeref = true \/
         q.hasOpaqueCAbiFfi = true \/
         q.requiresCompilerBackendTcb = true) :
    (classifyRustScope q).verdict = RustVerifyVerdict.unknown /\
    (classifyRustScope q).normativeApproved = false /\
    (classifyRustScope q).verdict != RustVerifyVerdict.checked /\
    (classifyRustScope q).verdict != RustVerifyVerdict.refuted := by
  have hcond :
      (q.hasRawPtrDeref || q.hasOpaqueCAbiFfi || q.requiresCompilerBackendTcb) = true := by
    cases h with
    | inl h1 => simp [h1]
    | inr h23 =>
        cases h23 with
        | inl h2 => simp [h2]
        | inr h3 => simp [h3]
  unfold classifyRustScope
  simp only [hcond, ite_true]
  decide

end RustDeepVerification
