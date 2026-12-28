import Std

/-!
W194: Real `ruby.h` native CRuby C extension contracts.

This module formalizes the bounded contract surface of a real CRuby native C
extension compiled as a shared library and loaded through Ruby `require`:

* `Init_<ext>` module registration and singleton method arity dispatch.
* `NUM2LONG` / `LONG2NUM` type checking for Ruby values.
* `RB_GC_GUARD` root pinning across a forced `rb_gc_start`.
* `rb_ensure` cleanup on the non-local `rb_raise` unwind path.
* Disjoint-buffer aliasing checks versus an overlapping copy counterexample.
* A source-availability gate that fails closed for opaque `.so` binaries.

All syntax in this file is pure ASCII.
-/

namespace NativeRubyCExt

/-! ## Ruby values and `NUM2LONG` type checking -/

inductive RubyVal where
  | fixnum (n : Int)
  | str (s : String)
  | nilVal
  | ary (xs : List RubyVal)
  deriving Repr, BEq

inductive CErr where
  | typeError (msg : String)
  | runtimeError (msg : String)
  deriving Repr, BEq, DecidableEq

/-- Only a tagged Fixnum is an acceptable integer argument. -/
def isIntegerVal : RubyVal -> Bool
  | RubyVal.fixnum _ => true
  | RubyVal.str _ => false
  | RubyVal.nilVal => false
  | RubyVal.ary _ => false

def num2longTypeErrorMessage : String :=
  "no implicit conversion into Integer"

/-- `NUM2LONG` checks the Ruby value before untagging the integer payload. -/
def rbNum2Long : RubyVal -> Except CErr Int
  | RubyVal.fixnum n => Except.ok n
  | RubyVal.str _ => Except.error (CErr.typeError num2longTypeErrorMessage)
  | RubyVal.nilVal => Except.error (CErr.typeError num2longTypeErrorMessage)
  | RubyVal.ary _ => Except.error (CErr.typeError num2longTypeErrorMessage)

/-- Theorem 2: non-Integer values raise `TypeError` instead of being read as
tagged raw bits, while Fixnum values convert to their exact integer payload. -/
theorem num2long_rejects_non_integer_with_type_error :
    rbNum2Long (RubyVal.str "bad") =
      Except.error (CErr.typeError num2longTypeErrorMessage) /\
    rbNum2Long RubyVal.nilVal =
      Except.error (CErr.typeError num2longTypeErrorMessage) /\
    rbNum2Long (RubyVal.fixnum 42) = Except.ok 42 /\
    (forall v : RubyVal,
      isIntegerVal v = false ->
      rbNum2Long v =
        Except.error (CErr.typeError num2longTypeErrorMessage)) /\
    (forall n : Int, rbNum2Long (RubyVal.fixnum n) = Except.ok n) := by
  constructor
  case left => rfl
  case right =>
    constructor
    case left => rfl
    case right =>
      constructor
      case left => rfl
      case right =>
        constructor
        case left =>
          intro v hv
          cases v with
          | fixnum n => simp [isIntegerVal] at hv
          | str s => rfl
          | nilVal => rfl
          | ary xs => rfl
        case right =>
          intro n
          rfl

/-! ## `Init_<ext>` module and method table -/

structure MethodEntry where
  modName : String
  methodName : String
  arity : Nat
  deriving Repr, BEq, DecidableEq

structure VMState where
  modules : List String
  methods : List MethodEntry
  deriving Repr, BEq, DecidableEq

def emptyVM : VMState := { modules := [], methods := [] }

def rbDefineModule (st : VMState) (name : String) : VMState :=
  if st.modules.contains name then st
  else { st with modules := name :: st.modules }

def rbDefineSingletonMethod (st : VMState) (modName methodName : String)
    (arity : Nat) : VMState :=
  let entry : MethodEntry :=
    { modName := modName, methodName := methodName, arity := arity }
  let kept := st.methods.filter
    (fun m => !(m.modName == modName && m.methodName == methodName))
  { st with methods := kept ++ [entry] }

def lookupMethod (st : VMState) (modName methodName : String) :
    Option MethodEntry :=
  st.methods.find?
    (fun m => m.modName == modName && m.methodName == methodName)

/-- Dispatch resolves a registered method and reports whether the given
argument count matches the registered arity. -/
def dispatch (st : VMState) (modName methodName : String) (argc : Nat) :
    Option (Prod MethodEntry Bool) :=
  match lookupMethod st modName methodName with
  | some m => some (m, m.arity == argc)
  | none => none

def probeModuleName : String := "NativeExtProbe"

/-- The `Init_native_ext_probe` registration sequence. -/
def initExt (st : VMState) : VMState :=
  let s1 := rbDefineModule st probeModuleName
  let s2 := rbDefineSingletonMethod s1 probeModuleName "safe_add" 2
  let s3 := rbDefineSingletonMethod s2 probeModuleName
    "gc_guarded_concat" 2
  let s4 := rbDefineSingletonMethod s3 probeModuleName "ensure_on_raise" 0
  let s5 := rbDefineSingletonMethod s4 probeModuleName "open_resources" 0
  rbDefineSingletonMethod s5 probeModuleName "aliasing_probe" 0

/-- Theorem 1: running `Init_ext` registers `(modName, methodName, arity)` in
the VM method table so Ruby dispatch resolves with matching arity. -/
theorem init_registers_method_with_exact_arity :
    (initExt emptyVM).modules.contains probeModuleName = true /\
    dispatch (initExt emptyVM) probeModuleName "safe_add" 2 =
      some ({ modName := probeModuleName,
              methodName := "safe_add", arity := 2 }, true) /\
    dispatch (initExt emptyVM) probeModuleName "safe_add" 1 =
      some ({ modName := probeModuleName,
              methodName := "safe_add", arity := 2 }, false) /\
    dispatch (initExt emptyVM) probeModuleName "gc_guarded_concat" 2 =
      some ({ modName := probeModuleName,
              methodName := "gc_guarded_concat", arity := 2 }, true) /\
    dispatch (initExt emptyVM) probeModuleName "ensure_on_raise" 0 =
      some ({ modName := probeModuleName,
              methodName := "ensure_on_raise", arity := 0 }, true) /\
    (forall (modName methodName : String) (arity argc : Nat),
      dispatch
        (rbDefineSingletonMethod (rbDefineModule emptyVM modName)
          modName methodName arity)
        modName methodName argc =
        some ({ modName := modName, methodName := methodName,
                arity := arity }, arity == argc)) := by
  constructor
  case left =>
    have hmod : (initExt emptyVM).modules = [probeModuleName] := rfl
    rw [hmod]
    simp
  case right =>
    constructor
    case left =>
      simp [initExt, dispatch, lookupMethod, rbDefineModule,
        rbDefineSingletonMethod, probeModuleName, emptyVM]
    case right =>
      constructor
      case left =>
        simp [initExt, dispatch, lookupMethod, rbDefineModule,
          rbDefineSingletonMethod, probeModuleName, emptyVM]
      case right =>
        constructor
        case left =>
          simp [initExt, dispatch, lookupMethod, rbDefineModule,
            rbDefineSingletonMethod, probeModuleName, emptyVM]
        case right =>
          constructor
          case left =>
            simp [initExt, dispatch, lookupMethod, rbDefineModule,
              rbDefineSingletonMethod, probeModuleName, emptyVM]
          case right =>
            intro modName methodName arity argc
            simp [dispatch, lookupMethod, rbDefineModule,
              rbDefineSingletonMethod, emptyVM]

/-! ## `RB_GC_GUARD` root pinning across `rb_gc_start` -/

structure GcObject where
  id : Nat
  value : RubyVal
  deriving Repr, BEq

structure GcHeap where
  objects : List GcObject
  roots : List Nat
  deriving Repr, BEq

/-- `RB_GC_GUARD(v)` pins the object handle in the GC root set. -/
def rbGcGuard (h : GcHeap) (id : Nat) : GcHeap :=
  { h with roots := id :: h.roots }

/-- Forced `rb_gc_start()` sweeps every object not reachable from a root. -/
def rbGcStart (h : GcHeap) : GcHeap :=
  { h with objects := h.objects.filter (fun o => h.roots.contains o.id) }

def lookupObject (h : GcHeap) (id : Nat) : Option RubyVal :=
  Option.map (fun o => o.value)
    (h.objects.find? (fun o => o.id == id))

/-- Guarded read followed by a forced GC start. -/
def gcGuardedRead (h : GcHeap) (id : Nat) : Option RubyVal :=
  let afterGuard := rbGcGuard h id
  let afterGc := rbGcStart afterGuard
  lookupObject afterGc id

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

def sampleGcHeap : GcHeap :=
  { objects := [{ id := 7, value := RubyVal.str "lean:ruby" }], roots := [] }

/-- Theorem 3: a VALUE pinned with `RB_GC_GUARD` survives a forced
`rb_gc_start()` and reads back its exact live value. -/
theorem rb_gc_guard_survives_forced_gc_start :
    gcGuardedRead sampleGcHeap 7 = some (RubyVal.str "lean:ruby") /\
    (forall (h : GcHeap) (id : Nat),
      gcGuardedRead h id = lookupObject h id) := by
  constructor
  case left =>
    simp [gcGuardedRead, rbGcGuard, rbGcStart, lookupObject, sampleGcHeap]
  case right =>
    intro h id
    dsimp only [gcGuardedRead, rbGcGuard, rbGcStart, lookupObject]
    have himp : forall o : GcObject,
        (o.id == id) = true ->
        ((id :: h.roots).contains o.id) = true := by
      intro o hoid
      have hid : o.id = id := beq_iff_eq.mp hoid
      subst hid
      exact List.contains_iff_mem.mpr (List.Mem.head h.roots)
    rw [find?_filter_of_imp h.objects
      (fun o => (id :: h.roots).contains o.id)
      (fun o => o.id == id) himp]

/-! ## `rb_ensure` cleanup across `rb_raise` -/

structure NativeResourceLedger where
  openResources : Nat
  deriving Repr, BEq, DecidableEq

inductive NativeExit where
  | normalReturn (value : Int)
  | rbRaise (exceptionId : Int)
  deriving Repr, BEq, DecidableEq

def acquireNativeResource (ledger : NativeResourceLedger) :
    NativeResourceLedger :=
  { ledger with openResources := ledger.openResources + 1 }

def releaseNativeResources (ledger : NativeResourceLedger) :
    NativeResourceLedger :=
  { ledger with openResources := 0 }

def leakedNativeResources (ledger : NativeResourceLedger) : Nat :=
  ledger.openResources

/-- `rb_ensure` runs the body and always runs the cleanup callback, including
on the non-local `rb_raise` unwind path. -/
def rbEnsure
    (body : NativeResourceLedger -> Prod NativeResourceLedger NativeExit)
    (cleanup : NativeResourceLedger -> NativeResourceLedger)
    (ledger : NativeResourceLedger) :
    Prod NativeResourceLedger NativeExit :=
  let afterBody := body ledger
  (cleanup afterBody.1, afterBody.2)

def normalExtBody (ledger : NativeResourceLedger) :
    Prod NativeResourceLedger NativeExit :=
  (acquireNativeResource ledger, NativeExit.normalReturn 0)

def raiseExtBody (ledger : NativeResourceLedger) :
    Prod NativeResourceLedger NativeExit :=
  (acquireNativeResource ledger, NativeExit.rbRaise 1)

/-- Theorem 4: even when the body triggers `rb_raise`, `rb_ensure` runs the
cleanup callback so net allocated native resources return to zero. -/
theorem rb_ensure_releases_native_resource_on_rb_raise :
    (let out := rbEnsure raiseExtBody releaseNativeResources
                  { openResources := 3 }
     leakedNativeResources out.1 = 0 /\
     out.2 = NativeExit.rbRaise 1) /\
    (forall ledger : NativeResourceLedger,
      (let out := rbEnsure raiseExtBody releaseNativeResources ledger
       leakedNativeResources out.1 = 0 /\
       out.2 = NativeExit.rbRaise 1) /\
      (let out := rbEnsure normalExtBody releaseNativeResources ledger
       leakedNativeResources out.1 = 0 /\
       out.2 = NativeExit.normalReturn 0)) := by
  constructor
  case left =>
    simp [rbEnsure, raiseExtBody, acquireNativeResource,
      releaseNativeResources, leakedNativeResources]
  case right =>
    intro ledger
    constructor <;>
      simp [rbEnsure, raiseExtBody, normalExtBody, acquireNativeResource,
        releaseNativeResources, leakedNativeResources]

/-! ## Disjoint-buffer aliasing and overlapping copy corruption -/

structure CBuffer where
  cells : List Int
  deriving Repr, BEq, DecidableEq

def bufferRead (buf : CBuffer) (addr : Nat) : Int :=
  buf.cells[addr]?.getD 0

def bufferSetAt : List Int -> Nat -> Int -> List Int
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: bufferSetAt xs n v

def bufferWrite (buf : CBuffer) (addr : Nat) (value : Int) : CBuffer :=
  { cells := bufferSetAt buf.cells addr value }

/-- Naive forward in-place copy: read index `i`, then write index `i` of the
destination region without any aliasing guard. -/
def copyForwardLoop (src dst : Nat) (buf : CBuffer) : Nat -> CBuffer
  | 0 => buf
  | n + 1 =>
      let previous := copyForwardLoop src dst buf n
      let value := bufferRead previous (src + n)
      bufferWrite previous (dst + n) value

def copyForward (src dst len : Nat) (buf : CBuffer) : CBuffer :=
  copyForwardLoop src dst buf len

def sliceOf (cells : List Int) (start len : Nat) : List Int :=
  (List.range len).map (fun i => cells[start + i]?.getD 0)

structure MemRegion where
  start : Nat
  size : Nat
  deriving Repr, BEq, DecidableEq

/-- Half-open disjointness check for two C memory regions. -/
def noAlias (a b : MemRegion) : Bool :=
  decide (a.start + a.size <= b.start || b.start + b.size <= a.start)

def srcRegion : MemRegion := { start := 0, size := 4 }
def dstOverlapRegion : MemRegion := { start := 2, size := 4 }
def dstDisjointRegion : MemRegion := { start := 4, size := 4 }
def initialBuffer : CBuffer :=
  { cells := [10, 20, 30, 40, 0, 0, 0, 0] }

/-- Theorem 5: concrete counterexample where an unguarded in-place forward copy
with overlapping source and destination corrupts the output, while a disjoint
destination copies the exact source region. -/
theorem aliased_buffer_overwrite_counterexample :
    noAlias srcRegion dstOverlapRegion = false /\
    noAlias srcRegion dstDisjointRegion = true /\
    (let corrupted := copyForward 0 2 4 initialBuffer
     let disjoint := copyForward 0 4 4 initialBuffer
     sliceOf corrupted.cells 2 4 = [10, 20, 10, 20] /\
     Not (sliceOf corrupted.cells 2 4 = [10, 20, 30, 40]) /\
     sliceOf disjoint.cells 4 4 = [10, 20, 30, 40]) := by
  decide

/-! ## Opaque binary `.so` fail-closed gate -/

inductive NativeExtVerdict where
  | proved
  | safe
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

structure NativeExtensionSource where
  hasCSource : Bool
  deriving Repr, BEq, DecidableEq

/-- Verify a native extension only when C source is available; opaque binaries
fail closed as `unknown`. -/
def verifyNativeExtension (ext : NativeExtensionSource) : NativeExtVerdict :=
  if ext.hasCSource then NativeExtVerdict.proved
  else NativeExtVerdict.unknown

/-- Theorem 6: an opaque `.so` without C source strictly fails closed and is
never classified as `proved` or `safe`. -/
theorem opaque_so_binary_without_source_fails_closed :
    verifyNativeExtension { hasCSource := false } = NativeExtVerdict.unknown /\
    (NativeExtVerdict.unknown != NativeExtVerdict.proved) /\
    (NativeExtVerdict.unknown != NativeExtVerdict.safe) /\
    (forall ext : NativeExtensionSource,
      ext.hasCSource = false ->
      verifyNativeExtension ext = NativeExtVerdict.unknown) := by
  constructor
  case left =>
    simp [verifyNativeExtension]
  case right =>
    constructor
    case left => decide
    case right =>
      constructor
      case left => decide
      case right =>
        intro ext h
        simp [verifyNativeExtension, h]

end NativeRubyCExt
