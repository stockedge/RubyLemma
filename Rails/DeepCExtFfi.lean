import Std

/-!
W189: Source-available C extension / FFI and Ruby C API contract verification.

This module models the bounded, source-available fragment of Ruby C extensions
and FFI calls:

* Ruby C API `VALUE` Fixnum tagging and untagging (`(n << 1) | 1`).
* A bounded C heap with GC mark/sweep and explicit `RB_GC_GUARD` roots.
* An unguarded-pointer use-after-free counterexample witness.
* Bounded C array indexing with `boundsCheck` and exact element access.
* `rb_raise` non-local unwind modelled through an `rb_ensure` cleanup wrapper.
* A source-availability gate that fails closed for opaque `.dll`/`.so` binaries.

All syntax in this file is pure ASCII.
-/

namespace DeepCExtFfi

/-! ## Ruby C API VALUE Fixnum tagging -/

/-- Ruby Fixnum tagging: `(n << 1) | 1` is represented as `2 * n + 1`. -/
def fixnumTag (n : Int) : Int := 2 * n + 1

/-- Ruby Fixnum untagging: arithmetic right shift by one. -/
def fixnumUntag (v : Int) : Int := (v - 1) / 2

/-- A tagged value is a Fixnum candidate iff it is odd. -/
def isFixnumVal (v : Int) : Bool := decide (v % 2 != 0)

/-- Theorem 1: tagging and untagging round-trip for every `Int`. -/
theorem value_fixnum_tag_untag_roundtrip (n : Int) :
    fixnumUntag (fixnumTag n) = n /\
    isFixnumVal (fixnumTag n) = true := by
  constructor
  case left =>
    unfold fixnumUntag fixnumTag
    have h : 2 * n + 1 - 1 = n * 2 := by omega
    exact Int.ediv_eq_of_eq_mul_left (by decide) h
  case right =>
    unfold isFixnumVal fixnumTag
    have h : 2 * n + 1 = 1 + 2 * n := by omega
    have hm : (2 * n + 1) % 2 = 1 := by
      rw [h, Int.add_mul_emod_self_left]
      decide
    simp only [hm]
    decide

/-! ## Bounded C heap, GC roots and `RB_GC_GUARD` -/

structure HeapObj where
  handle : Nat
  live : Bool
  deriving Repr, BEq, DecidableEq

structure HeapState where
  heap : List HeapObj
  gcRoots : List Nat
  deriving Repr, BEq, DecidableEq

/-- Look up the first heap object with the given handle. -/
def heapLookup (st : HeapState) (h : Nat) : Option HeapObj :=
  st.heap.find? (fun obj => obj.handle == h)

/-- `RB_GC_GUARD(h)` pins handle `h` in the root set. -/
def rbGcGuard (st : HeapState) (h : Nat) : HeapState :=
  { st with gcRoots := h :: st.gcRoots }

/-- A handle is rooted iff it is present in `gcRoots`. -/
def gcRooted (st : HeapState) (h : Nat) : Bool :=
  st.gcRoots.contains h

/-- Sweep all heap objects whose handle is not reachable from `gcRoots`. -/
def gcSweep (st : HeapState) : HeapState :=
  { st with heap := st.heap.filter (fun obj => st.gcRoots.contains obj.handle) }

private theorem find?_filter_of_imp {alpha : Type} (l : List alpha)
    (pred : alpha -> Bool) (q : alpha -> Bool)
    (himp : forall x : alpha, q x = true -> pred x = true) :
    (l.filter pred).find? q = l.find? q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      cases hq : q x with
      | true =>
          have hpred : pred x = true := himp x hq
          simp only [List.filter, hpred, List.find?_cons, hq]
      | false =>
          cases hp : pred x with
          | true =>
              simp only [List.filter, hp, List.find?_cons, hq, ih]
          | false =>
              simp only [List.filter, hp, List.find?_cons, hq, ih]

/-- Theorem 2: an object handle pinned with `RB_GC_GUARD` survives GC sweep. -/
theorem rb_gc_guard_preserves_live_object (st : HeapState) (h : Nat) :
    heapLookup (gcSweep (rbGcGuard st h)) h = heapLookup st h := by
  unfold heapLookup gcSweep rbGcGuard
  have himp : forall obj : HeapObj,
      (obj.handle == h) = true ->
      ((h :: st.gcRoots).contains obj.handle) = true := by
    intro obj hobj
    have hbeq : obj.handle = h := beq_iff_eq.mp hobj
    subst hbeq
    exact List.contains_iff_mem.mpr (List.Mem.head st.gcRoots)
  exact find?_filter_of_imp st.heap
    (fun obj => (h :: st.gcRoots).contains obj.handle)
    (fun obj => obj.handle == h) himp

/-! ## Use-after-free counterexample -/

inductive MemError where
  | useAfterFree
  | outOfBounds
  deriving Repr, BEq, DecidableEq

/-- Dereference a handle; a missing handle models a use-after-free. -/
def derefHandle (st : HeapState) (h : Nat) : Except MemError HeapObj :=
  match heapLookup st h with
  | some obj => Except.ok obj
  | none => Except.error MemError.useAfterFree

/-- Concrete heap with object handle 1 alive but not pinned in `gcRoots`. -/
def unguardedState : HeapState :=
  { heap := [{ handle := 1, live := true }], gcRoots := [] }

/-- Theorem 3: without `RB_GC_GUARD`, GC sweep collects the object and the
subsequent dereference triggers `MemError.useAfterFree`. -/
theorem unguarded_pointer_gc_uaf_counterexample :
    gcRooted unguardedState 1 = false /\
    heapLookup (gcSweep unguardedState) 1 = none /\
    derefHandle (gcSweep unguardedState) 1 =
      Except.error MemError.useAfterFree := by
  have hroot : gcRooted unguardedState 1 = false := by decide
  have hlook : heapLookup (gcSweep unguardedState) 1 = none := by decide
  have hderef : derefHandle (gcSweep unguardedState) 1 =
      Except.error MemError.useAfterFree := by
    unfold derefHandle
    rw [hlook]
  exact And.intro hroot (And.intro hlook hderef)

/-! ## Bounded C array indexing -/

structure CArray where
  data : List Int
  deriving Repr, BEq, DecidableEq

def CArray.length (buf : CArray) : Nat := buf.data.length

/-- Bounds check for a C array buffer and signed index. -/
def boundsCheck (buf : CArray) (i : Int) : Bool :=
  decide (0 <= i) && decide (i < Int.ofNat buf.length)

/-- Total list update: replace element at `i` if it is in bounds. -/
def listSetAt : List Int -> Nat -> Int -> List Int
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSetAt xs n v

/-- Guarded C array read. -/
def cArrayRead (buf : CArray) (i : Int) : Except MemError Int :=
  if boundsCheck buf i then
    match buf.data[i.toNat]? with
    | some v => Except.ok v
    | none => Except.error MemError.outOfBounds
  else
    Except.error MemError.outOfBounds

/-- Guarded C array write. -/
def cArrayWrite (buf : CArray) (i : Int) (v : Int) : Except MemError CArray :=
  if boundsCheck buf i then
    if i.toNat < buf.data.length then
      Except.ok { data := listSetAt buf.data i.toNat v }
    else
      Except.error MemError.outOfBounds
  else
    Except.error MemError.outOfBounds

private theorem listSetAt_get?_self (xs : List Int) (i : Nat) (v : Int)
    (h : i < xs.length) :
    (listSetAt xs i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => cases i <;> simp at h
  | cons x xs ih =>
      cases i with
      | zero => simp [listSetAt]
      | succ k =>
          simp only [listSetAt, List.getElem?_cons_succ]
          apply ih
          simp only [List.length_cons] at h
          exact Nat.lt_of_succ_lt_succ h

private theorem listSetAt_length (xs : List Int) (i : Nat) (v : Int) :
    (listSetAt xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [listSetAt]
  | cons x xs ih =>
      cases i with
      | zero => simp [listSetAt]
      | succ k =>
          simp only [listSetAt, List.length_cons, ih]

/-- Theorem 4: guarded C array read and write never trigger an out-of-bounds
memory error and return/store the exact element. -/
theorem bounded_c_array_access_memory_safe
    (buf : CArray) (i : Int) (v : Int)
    (h0 : 0 <= i)
    (hlt : i < Int.ofNat buf.length) :
    boundsCheck buf i = true /\
    (exists x : Int,
      cArrayRead buf i = Except.ok x /\
      buf.data[i.toNat]? = some x) /\
    (exists buf' : CArray,
      cArrayWrite buf i v = Except.ok buf' /\
      buf'.data[i.toNat]? = some v /\
      buf'.length = buf.length) := by
  have hbc : boundsCheck buf i = true := by
    unfold boundsCheck
    have h0b : decide (0 <= i) = true := decide_eq_true h0
    have hltb : decide (i < Int.ofNat buf.length) = true := decide_eq_true hlt
    simp only [h0b, hltb, Bool.and_self]
  have hnat : i.toNat < buf.data.length :=
    (Int.toNat_lt h0).2 hlt
  constructor
  case left =>
    exact hbc
  case right =>
    constructor
    case left =>
      let x : Int := buf.data[i.toNat]'hnat
      refine Exists.intro x ?_
      constructor
      case left =>
        unfold cArrayRead
        simp only [hbc, List.getElem?_eq_getElem hnat, ite_true]
        rfl
      case right =>
        exact List.getElem?_eq_getElem hnat
    case right =>
      refine Exists.intro { data := listSetAt buf.data i.toNat v } ?_
      constructor
      case left =>
        unfold cArrayWrite
        simp only [hbc, hnat, ite_true]
      case right =>
        constructor
        case left =>
          exact listSetAt_get?_self buf.data i.toNat v hnat
        case right =>
          simp only [CArray.length, listSetAt_length]

/-! ## `rb_raise` unwind and `rb_ensure` cleanup contract -/

structure ResourceLedger where
  openHandles : Nat
  deriving Repr, BEq, DecidableEq

inductive CExit where
  | normalReturn (value : Int)
  | rbRaise (exceptionName : Int)
  deriving Repr, BEq, DecidableEq

def acquireHandle (ledger : ResourceLedger) : ResourceLedger :=
  { ledger with openHandles := ledger.openHandles + 1 }

def cleanupAllHandles (ledger : ResourceLedger) : ResourceLedger :=
  { ledger with openHandles := 0 }

def netLeakedHandles (ledger : ResourceLedger) : Nat := ledger.openHandles

/-- `rb_ensure`: execute the body, then run cleanup on every exit path,
including the non-local `rb_raise` unwind path. -/
def rbEnsure (body : ResourceLedger -> Prod ResourceLedger CExit)
    (cleanup : ResourceLedger -> ResourceLedger)
    (ledger : ResourceLedger) : Prod ResourceLedger CExit :=
  let afterBody := body ledger
  (cleanup afterBody.1, afterBody.2)

def normalBody (ledger : ResourceLedger) : Prod ResourceLedger CExit :=
  (acquireHandle ledger, CExit.normalReturn 0)

def raiseBody (ledger : ResourceLedger) : Prod ResourceLedger CExit :=
  (acquireHandle ledger, CExit.rbRaise 1)

/-- Theorem 5: acquiring a handle inside an `rb_ensure` wrapper leaves net
leaked resources = 0 on both normal return and `rb_raise` non-local exit. -/
theorem rb_raise_cleanup_preserves_resource_balance (ledger : ResourceLedger) :
    (let out := rbEnsure normalBody cleanupAllHandles ledger
     netLeakedHandles out.1 = 0 /\
     out.2 = CExit.normalReturn 0) /\
    (let out := rbEnsure raiseBody cleanupAllHandles ledger
     netLeakedHandles out.1 = 0 /\
     out.2 = CExit.rbRaise 1) := by
  constructor <;>
    simp [rbEnsure, normalBody, raiseBody, acquireHandle,
      cleanupAllHandles, netLeakedHandles]

/-! ## Source-availability gate -/

inductive VerifyOutcome where
  | proved
  | safe
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

structure CSourceGate where
  hasCSource : Bool
  deriving Repr, BEq, DecidableEq

/-- Verify only when C source is available; opaque binaries fail closed. -/
def verifyCSource (gate : CSourceGate) : VerifyOutcome :=
  if gate.hasCSource then
    VerifyOutcome.proved
  else
    VerifyOutcome.unknown

/-- Theorem 6: an opaque `.dll`/`.so` without C source strictly fails closed. -/
theorem opaque_binary_without_source_fails_closed :
    verifyCSource { hasCSource := false } = VerifyOutcome.unknown /\
    (VerifyOutcome.unknown != VerifyOutcome.proved) /\
    (VerifyOutcome.unknown != VerifyOutcome.safe) /\
    (forall gate : CSourceGate,
      gate.hasCSource = false -> verifyCSource gate = VerifyOutcome.unknown) := by
  constructor
  case left =>
    simp [verifyCSource]
  case right =>
    constructor
    case left =>
      decide
    case right =>
      constructor
      case left =>
        decide
      case right =>
        intro gate h
        simp [verifyCSource, h]

end DeepCExtFfi
