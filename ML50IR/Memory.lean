/-!
# ML50-14 Memory IR: allocation, ownership, alias, and undefined behaviour

Bounded executable model for the #99 acceptance criteria.  The model is
deliberately small: a flat list of blocks, byte-sized cells, no allocator
reuse, and no address arithmetic beyond a single block.  Anything outside the
model is reported as `unsupported`, never as a normal value.

The model keeps the C pointer profile and the Rust borrow profile as separate
types.  There is no coercion between them, so a C assumption cannot silently
become a Rust assumption (or the other way round).
-/

namespace ML50IR.Memory

/-- Undefined-behaviour classes that the bounded model can detect. -/
inductive UB where
  | useAfterFree
  | outOfBounds
  | uninitializedRead
  | doubleFree
  | invalidPointer
  | useAfterMove
  | aliasingViolation
  | borrowConflict
  | nullDereference
  deriving Repr, BEq, DecidableEq

/-- A failed step is either a detected UB or a construct outside the model.
`unsupported` is fail-closed: consumers must not substitute a normal value. -/
inductive Failure where
  | ub (kind : UB)
  | unsupported (reason : String)
  deriving Repr, BEq, DecidableEq

/-- A byte cell.  `none` means uninitialised, `some n` is a concrete byte. -/
abbrev Cell := Option Nat

/-- One allocation.  `bytes` is always intended to have length `size`; a
short list is treated as uninitialised rather than as an arbitrary value. -/
structure Block where
  id : Nat
  size : Nat
  live : Bool
  bytes : List Cell
  deriving Repr, BEq, DecidableEq

/-- A fresh-id allocator with a bounded heap.  `nextId` is monotone; freed
blocks are kept so use-after-free remains observable. -/
structure Mem where
  blocks : List Block
  nextId : Nat
  deriving Repr, BEq, DecidableEq

def Mem.empty : Mem := { blocks := [], nextId := 0 }

/-- Maximum allocation accepted by this bounded model. -/
def maxAllocation : Nat := 4096

def findBlock (m : Mem) (id : Nat) : Option Block :=
  m.blocks.find? (fun b => b.id == id)

/-- Replace the block with `id` when present. -/
def replaceBlock (m : Mem) (b : Block) : Mem :=
  { m with blocks := m.blocks.map (fun old => if old.id == b.id then b else old) }

/-- Read one cell.  Bounds are checked before the list index, so a malformed
short block still yields `uninitializedRead`, not an arbitrary value. -/
def readBlock (b : Block) (off : Nat) : Except Failure Nat :=
  if !b.live then
    .error (.ub .useAfterFree)
  else if off >= b.size then
    .error (.ub .outOfBounds)
  else
    match b.bytes[off]? with
    | some (some v) => .ok v
    | _ => .error (.ub .uninitializedRead)

def read (m : Mem) (id off : Nat) : Except Failure Nat :=
  match findBlock m id with
  | none => .error (.ub .invalidPointer)
  | some b => readBlock b off

/-- Read is total in the sense that a successful result carries its proof
obligations.  In particular, a successful read is always live, in bounds and
initialised: UB is never replaced by an arbitrary normal value. -/
theorem readBlock_ok_implies_initialized {b : Block} {off v : Nat}
    (h : readBlock b off = .ok v) :
    b.live = true ∧ off < b.size ∧ b.bytes[off]? = some (some v) := by
  unfold readBlock at h
  split at h
  · cases h
  · rename_i hlive
    split at h
    · cases h
    · rename_i hoob
      split at h
      · rename_i v' hv
        cases h
        exact ⟨by simpa using hlive, by omega, hv⟩
      · cases h

theorem read_ok_implies_initialized {m : Mem} {id off v : Nat}
    (h : read m id off = .ok v) :
    ∃ b, findBlock m id = some b ∧ b.live = true ∧ off < b.size ∧
      b.bytes[off]? = some (some v) := by
  unfold read at h
  split at h
  · cases h
  · rename_i b hb
    exact ⟨b, hb, readBlock_ok_implies_initialized h⟩

/-- Write one cell.  A write does not require the cell to be initialised. -/
def writeBlock (b : Block) (off v : Nat) : Except Failure Block :=
  if !b.live then
    .error (.ub .useAfterFree)
  else if off >= b.size then
    .error (.ub .outOfBounds)
  else
    .ok { b with bytes := b.bytes.set off (some v) }

def write (m : Mem) (id off v : Nat) : Except Failure Mem :=
  match findBlock m id with
  | none => .error (.ub .invalidPointer)
  | some b =>
    match writeBlock b off v with
    | .ok b' => .ok (replaceBlock m b')
    | .error e => .error e

/-- Free marks a live block freed and keeps its bytes for UAF detection. -/
def freeBlock (b : Block) : Except Failure Block :=
  if b.live then .ok { b with live := false } else .error (.ub .doubleFree)

def free (m : Mem) (id : Nat) : Except Failure Mem :=
  match findBlock m id with
  | none => .error (.ub .invalidPointer)
  | some b =>
    match freeBlock b with
    | .ok b' => .ok (replaceBlock m b')
    | .error e => .error e

/-- Allocation.  Zero-sized and over-large allocations are outside the model
(malloc(0) is implementation-defined; huge heaps are not represented). -/
def alloc (m : Mem) (size : Nat) : Except Failure (Prod Nat Mem) :=
  if size = 0 then
    .error (.unsupported "zero-size allocation is implementation-defined")
  else if size > maxAllocation then
    .error (.unsupported "allocation exceeds bounded model")
  else
    let id := m.nextId
    let b : Block := { id := id, size := size, live := true,
                       bytes := List.replicate size none }
    .ok (id, { blocks := b :: m.blocks, nextId := id + 1 })

/-- Overlap of two ranges in the same block.  Distinct blocks never alias in
this model; provenance and address arithmetic are explicitly unsupported. -/
def alias (id1 off1 len1 id2 off2 len2 : Nat) : Bool :=
  id1 == id2 && off1 < off2 + len2 && off2 < off1 + len1

theorem alias_symmetric (a b c d e f : Nat) :
    alias a b c d e f = alias d e f a b c := by
  unfold alias
  by_cases h : a = d
  · subst h
    simp only [beq_self_eq_true, Bool.true_and]
    rw [Bool.and_comm]
  · have h' : (a == d) = false := by simp [h]
    have h'' : (d == a) = false := by simp [Ne.symm h]
    simp [h', h'']

/-- Operations that the bounded memory model does not represent.  They must
reach the consumer as `unsupported`, not as a guessed normal result. -/
inductive MemOp where
  | alloc | read | write | free
  | realloc | volatileRead | volatileWrite | atomicCas | foreignCall
  | longjmp | pointerToInt | pointerArith
  deriving Repr, BEq, DecidableEq

def opSupport : MemOp -> Except String Unit
  | .alloc | .read | .write | .free => .ok ()
  | .realloc => .error "realloc is outside the bounded allocator model"
  | .volatileRead | .volatileWrite => .error "volatile access is outside the memory model"
  | .atomicCas => .error "atomics are outside the memory model"
  | .foreignCall => .error "foreign calls are outside the memory model"
  | .longjmp => .error "longjmp is outside the memory model"
  | .pointerToInt => .error "pointer-to-int casts are outside the memory model"
  | .pointerArith => .error "pointer arithmetic is outside the bounded block model"

theorem realloc_unsupported :
    opSupport .realloc = .error "realloc is outside the bounded allocator model" := rfl

theorem volatile_unsupported :
    opSupport .volatileRead = .error "volatile access is outside the memory model" := rfl

/-- C pointer assumptions.  `strictAliasing` and provenance are not modelled;
the profile records that fact instead of assuming them. -/
structure CPointerAssumptions where
  strictAliasingModeled : Bool
  provenanceModeled : Bool
  nullDerefIsUB : Bool
  outOfBoundsIsUB : Bool
  useAfterFreeIsUB : Bool
  uninitializedReadIsUB : Bool
  volatileModeled : Bool
  atomicsModeled : Bool
  deriving Repr, BEq, DecidableEq

def cProfile : CPointerAssumptions :=
  { strictAliasingModeled := false
    provenanceModeled := false
    nullDerefIsUB := true
    outOfBoundsIsUB := true
    useAfterFreeIsUB := true
    uninitializedReadIsUB := true
    volatileModeled := false
    atomicsModeled := false }

/-- Rust borrow assumptions.  These are not derived from `CPointerAssumptions`;
the profile is a separate type on purpose. -/
structure RustBorrowAssumptions where
  borrowCheck : Bool
  aliasingXor : Bool
  movesTracked : Bool
  unsafeModeled : Bool
  interiorMutabilityModeled : Bool
  deriving Repr, BEq, DecidableEq

def rustProfile : RustBorrowAssumptions :=
  { borrowCheck := true
    aliasingXor := true
    movesTracked := true
    unsafeModeled := false
    interiorMutabilityModeled := false }

/-- Tagged profile.  The constructors keep the two assumption sets disjoint. -/
inductive MemoryProfile where
  | c (assumptions : CPointerAssumptions)
  | rust (assumptions : RustBorrowAssumptions)
  deriving Repr, BEq, DecidableEq

def profileKind : MemoryProfile -> String
  | .c _ => "c-pointer"
  | .rust _ => "rust-borrow"

theorem c_profile_is_c : profileKind (.c cProfile) = "c-pointer" := rfl
theorem rust_profile_is_rust : profileKind (.rust rustProfile) = "rust-borrow" := rfl
theorem c_profile_is_not_rust : profileKind (.c cProfile) ≠ profileKind (.rust rustProfile) := by
  decide

/-- Rust ownership states for one boxed value. -/
inductive BorrowState where
  | owned
  | moved
  | shared (count : Nat)
  | mutBorrowed
  deriving Repr, BEq, DecidableEq

structure RustBox where
  id : Nat
  state : BorrowState
  deriving Repr, BEq, DecidableEq

def RustBox.fresh (id : Nat) : RustBox := { id := id, state := .owned }

def moveBox (b : RustBox) : Except Failure RustBox :=
  match b.state with
  | .owned => .ok { b with state := .moved }
  | _ => .error (.ub .useAfterMove)

def sharedBorrow (b : RustBox) : Except Failure RustBox :=
  match b.state with
  | .owned => .ok { b with state := .shared 1 }
  | .shared n => .ok { b with state := .shared (n + 1) }
  | _ => .error (.ub .borrowConflict)

def mutBorrow (b : RustBox) : Except Failure RustBox :=
  match b.state with
  | .owned => .ok { b with state := .mutBorrowed }
  | _ => .error (.ub .borrowConflict)

def readShared (b : RustBox) : Except Failure Unit :=
  match b.state with
  | .shared _ => .ok ()
  | .moved => .error (.ub .useAfterMove)
  | _ => .error (.ub .borrowConflict)

def writeMut (b : RustBox) : Except Failure RustBox :=
  match b.state with
  | .mutBorrowed => .ok b
  | .moved => .error (.ub .useAfterMove)
  | _ => .error (.ub .borrowConflict)

/-- Extract the UB class of a failed step; `.none` for success/unsupported. -/
def ubKind? : Except Failure α -> Option UB
  | .error (.ub k) => some k
  | _ => none

def movedOnce : Except Failure RustBox := do
  let b <- moveBox (RustBox.fresh 0)
  moveBox b

theorem move_twice_fails : ubKind? movedOnce = some .useAfterMove := by decide

def aliasThenMove : Except Failure RustBox := do
  let b <- sharedBorrow (RustBox.fresh 0)
  moveBox b

theorem shared_then_move_fails : ubKind? aliasThenMove = some .useAfterMove := by decide

def sharedThenMut : Except Failure RustBox := do
  let b <- sharedBorrow (RustBox.fresh 0)
  mutBorrow b

theorem shared_then_mut_fails : ubKind? sharedThenMut = some .borrowConflict := by decide

/-- One scripted memory step, used by the executable fixtures. -/
inductive Step where
  | alloc (size : Nat)
  | write (id off value : Nat)
  | read (id off : Nat)
  | free (id : Nat)
  deriving Repr, BEq, DecidableEq

def runStep (m : Mem) : Step -> Except Failure Mem
  | .alloc size => do
    let (_, m') <- alloc m size
    .ok m'
  | .write id off value => write m id off value
  | .read id off => do
    let _ <- read m id off
    .ok m
  | .free id => free m id

def runSteps (m : Mem) : List Step -> Except Failure Mem
  | [] => .ok m
  | s :: rest => do
    let m' <- runStep m s
    runSteps m' rest

def uafScript : List Step :=
  [.alloc 1, .write 0 0 7, .free 0, .read 0 0]

def oobScript : List Step :=
  [.alloc 1, .write 0 1 7]

def uninitScript : List Step :=
  [.alloc 1, .read 0 0]

def doubleFreeScript : List Step :=
  [.alloc 1, .free 0, .free 0]

def safeScript : List Step :=
  [.alloc 1, .write 0 0 7, .read 0 0, .free 0]

#eval runSteps Mem.empty uafScript
#eval runSteps Mem.empty oobScript
#eval runSteps Mem.empty uninitScript
#eval runSteps Mem.empty doubleFreeScript
#eval runSteps Mem.empty safeScript

end ML50IR.Memory
