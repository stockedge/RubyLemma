import ML50.ExtendedIR

namespace ML50.Memory

inductive Fault where
  | invalid | freed | bounds | uninitialized | conflict | expired | nonBase | wrongModel
  deriving Repr, DecidableEq

inductive Model where
  | c | rust
  deriving DecidableEq

structure Ptr where
  id : Nat
  offset : Int := 0
  loan : Option Nat := none

structure Block where
  model : Model
  size : Nat
  cells : Int → Option Int := fun _ => none
  shared : List Nat := []
  exclusive : Option Nat := none

structure Heap where
  next : Nat := 0
  blocks : Nat → Option Block := fun _ => none
  ticket : Nat := 0

def put (h : Heap) (id : Nat) (b : Option Block) : Heap :=
  { h with blocks := fun k => if k = id then b else h.blocks k }

def alloc (h : Heap) (model : Model) (size : Nat) : Heap × Ptr :=
  ({ put h h.next (some { model, size }) with next := h.next + 1 }, { id := h.next })

def alias (p q : Ptr) : Prop := p.id = q.id ∧ p.offset = q.offset

def lookup (h : Heap) (p : Ptr) : Except Fault Block :=
  if p.id ≥ h.next then .error .invalid else
    match h.blocks p.id with
    | none => .error .freed
    | some b => .ok b

def permit (b : Block) (p : Ptr) (writing : Bool) : Except Fault Unit :=
  match b.model, p.loan with
  | .c, none => .ok ()
  | .c, some _ => .error .wrongModel
  | .rust, none =>
    if b.exclusive.isSome || (writing && !b.shared.isEmpty) then .error .conflict else .ok ()
  | .rust, some t =>
    if b.exclusive = some t then .ok ()
    else if b.shared.contains t then
      if writing then .error .conflict else .ok ()
    else .error .expired

def access (h : Heap) (p : Ptr) (writing : Bool) : Except Fault Block := do
  let b ← lookup h p
  permit b p writing
  if p.offset < 0 ∨ p.offset ≥ (b.size : Int) then throw .bounds
  return b

def read (h : Heap) (p : Ptr) : Except Fault Int := do
  let b ← access h p false
  match b.cells p.offset with
  | none => throw .uninitialized
  | some x => return x

def write (h : Heap) (p : Ptr) (v : Int) : Except Fault Heap := do
  let b ← access h p true
  return put h p.id (some { b with cells := fun i => if i = p.offset then some v else b.cells i })

def free (h : Heap) (p : Ptr) : Except Fault Heap := do
  let b ← lookup h p
  if p.offset ≠ 0 then throw .nonBase
  if p.loan.isSome then throw .conflict
  permit b p true
  return put h p.id none

def borrow (h : Heap) (p : Ptr) (unique : Bool) : Except Fault (Heap × Ptr) := do
  let b ← lookup h p
  if b.model ≠ .rust then throw .wrongModel
  if p.loan.isSome then throw .conflict
  permit b p unique
  let updated := if unique then { b with exclusive := some h.ticket }
                 else { b with shared := h.ticket :: b.shared }
  return ({ put h p.id (some updated) with ticket := h.ticket + 1 }, { p with loan := some h.ticket })

def release (h : Heap) (p : Ptr) : Except Fault Heap := do
  let b ← lookup h p
  if b.model ≠ .rust then throw .wrongModel
  let some t := p.loan | throw .expired
  permit b p false
  return put h p.id (some { b with shared := b.shared.erase t, exclusive := if b.exclusive = some t then none else b.exclusive })

theorem failed_read (h : Heap) (p : Ptr) (e : Fault) (bad : access h p false = .error e) :
    read h p = .error e := by
  unfold read
  rw [bad]
  rfl

theorem failed_write (h : Heap) (p : Ptr) (e : Fault) (bad : access h p true = .error e) :
    write h p v = .error e := by
  unfold write
  rw [bad]
  rfl

theorem uninitialized_read (h : Heap) (p : Ptr) (b : Block)
    (ok : access h p false = .ok b) (empty : b.cells p.offset = none) :
    read h p = .error .uninitialized := by
  unfold read
  rw [ok]
  change (match b.cells p.offset with | none => Except.error Fault.uninitialized | some x => .ok x) = _
  rw [empty]

theorem freed_alias (h : Heap) (p q : Ptr) (same : p.id = q.id) (live : p.id < h.next) :
    read (put h p.id none) q = .error .freed := by
  apply failed_read
  unfold access lookup
  simp [put, ← same, Nat.not_le_of_lt live]
  rfl

theorem fresh_id (h : Heap) (m : Model) (n : Nat) (p : Ptr) (old : p.id < h.next) :
    (alloc h m n).2.id ≠ p.id := Nat.ne_of_gt old

theorem other_block (h : Heap) (i j : Nat) (b : Option Block) (diff : j ≠ i) :
    (put h i b).blocks j = h.blocks j := by simp [put, diff]

theorem shared_no_write (b : Block) (p : Ptr) (rust : b.model = .rust)
    (owner : p.loan = none) (active : b.shared.isEmpty = false) :
    permit b p true = .error .conflict := by simp [permit, rust, owner, active]

theorem free_invalidates (h h' : Heap) (p q : Ptr) (same : p.id = q.id)
    (ok : free h p = .ok h') : read h' q = .error .freed := by
  unfold free lookup at ok
  split at ok
  · contradiction
  next valid =>
    split at ok
    · contradiction
    next b _ =>
      cases hp : permit b p true <;>
        simp [bind, Except.bind, hp, pure, Except.pure, throw, throwThe] at ok
      all_goals split at ok <;> try contradiction
      all_goals split at ok <;> try contradiction
      all_goals injection ok with eq; subst h'; exact freed_alias h p q same (Nat.lt_of_not_ge valid)

theorem outside (h : Heap) (p : Ptr) (b : Block) (w : Bool)
    (live : lookup h p = .ok b) (allowed : permit b p w = .ok ())
    (bad : p.offset < 0 ∨ p.offset ≥ (b.size : Int)) :
    access h p w = .error .bounds := by
  unfold access
  rw [live]
  simp [bind, Except.bind, allowed, bad]
  rfl

theorem alias_read_after_write (h : Heap) (p q : Ptr) (b : Block) (v : Int)
    (same : alias p q) (live : p.id < h.next) (ok : access h p true = .ok b)
    (inside : ¬ (q.offset < 0 ∨ q.offset ≥ (b.size : Int)))
    (allowed : permit b q false = .ok ()) :
    (write h p v >>= fun h' => read h' q) = .ok v := by
  unfold write
  rw [ok]
  have valid : ¬ q.id ≥ h.next := by rw [← same.1]; exact Nat.not_le_of_lt live
  have perm : ∀ cells, permit { b with cells := cells } q false = .ok () := fun _ => allowed
  simp [bind, Except.bind, pure, Except.pure, read, access, lookup, put, valid,
    same.1, same.2, inside, perm]

end ML50.Memory
