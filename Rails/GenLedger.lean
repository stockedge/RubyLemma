import Init

namespace GenLedger

/-- A serializable transfer and its outbox row are published as a single snapshot.
    Pending writes cannot be read through the committed view. -/
structure Snapshot where
  debit : Int
  credit : Int
  events : List Nat
  deriving DecidableEq

structure Tx where
  committed : Snapshot
  pending : Option Snapshot

def start (s : Snapshot) : Tx := ⟨s, some s⟩

def change (t : Tx) (f : Snapshot → Snapshot) : Tx :=
  { t with pending := t.pending.map f }

def transfer (s : Snapshot) (amount : Int) (id : Nat) : Tx :=
  let a := change (start s) fun p => { p with debit := p.debit - amount }
  let b := change a fun p => { p with credit := p.credit + amount }
  change b fun p => { p with events := id :: p.events }

def finish (t : Tx) (commit : Bool) : Snapshot :=
  if commit then t.pending.getD t.committed else t.committed

theorem isolated (t : Tx) (f : Snapshot → Snapshot) :
    (change t f).committed = t.committed := rfl

theorem rollback (t : Tx) : finish t false = t.committed := rfl

theorem atomic_publish (s : Snapshot) (amount : Int) (id : Nat) (commit : Bool) :
    finish (transfer s amount id) commit =
      if commit then ⟨s.debit - amount, s.credit + amount, id :: s.events⟩ else s := by
  cases commit <;> rfl

def valid (total : Int) (s : Snapshot) : Prop :=
  s.debit + s.credit = total ∧ 0 ≤ s.debit ∧ 0 ≤ s.credit ∧ s.events.Nodup

inductive History (initial : Snapshot) : Snapshot → Prop where
  | nil : History initial initial
  | step {s : Snapshot} (before : History initial s) (amount : Int) (id : Nat)
      (nonneg : 0 ≤ amount) (funded : amount ≤ s.debit) (fresh : id ∉ s.events)
      (commit : Bool) : History initial (finish (transfer s amount id) commit)

theorem committed_consistency {s t : Snapshot} {total : Int}
    (initial : valid total s) (history : History s t) : valid total t := by
  induction history with
  | nil => exact initial
  | step before amount id nonneg funded fresh commit ih =>
    rw [atomic_publish]
    cases commit
    · exact ih
    · obtain ⟨sum, left, right, unique⟩ := ih
      simp [valid, fresh, unique]
      omega

/-- A well-bracketed program over the pending DB and outbox snapshot. -/
inductive Work where
  | write (f : Snapshot → Snapshot)
  | seq (left right : Work)
  | nested (keep : Bool) (body : Work)

def Work.eval : Work → Snapshot → Snapshot
  | .write f, s => f s
  | .seq a b, s => b.eval (a.eval s)
  | .nested keep body, s => if keep then body.eval s else s

inductive Action where
  | write (f : Snapshot → Snapshot)
  | save
  | close (keep : Bool)

def Work.emit : Work → List Action
  | .write f => [.write f]
  | .seq a b => a.emit ++ b.emit
  | .nested keep body => .save :: (body.emit ++ [.close keep])

def runFrames : List Action → Snapshot → List Snapshot → Option (Snapshot × List Snapshot)
  | [], s, stack => some (s, stack)
  | .write f :: rest, s, stack => runFrames rest (f s) stack
  | .save :: rest, s, stack => runFrames rest s (s :: stack)
  | .close _ :: _, _, [] => none
  | .close keep :: rest, s, prev :: stack =>
    runFrames rest (if keep then s else prev) stack

theorem savepoint_preserves (w : Work) (s : Snapshot) (stack : List Snapshot)
    (rest : List Action) :
    runFrames (w.emit ++ rest) s stack = runFrames rest (w.eval s) stack := by
  induction w generalizing s stack rest with
  | write => rfl
  | seq a b ha hb => simp only [Work.emit, List.append_assoc, ha, hb, Work.eval]
  | nested keep body ih =>
    simp only [Work.emit, List.cons_append, List.append_assoc, runFrames, ih, Work.eval,
      List.nil_append]

theorem rollback_after_release (s : Snapshot) (w : Work) (stack : List Snapshot) :
    runFrames (Work.nested false (.nested true w)).emit s stack = some (s, stack) := by
  simpa [Work.eval, runFrames] using
    savepoint_preserves (.nested false (.nested true w)) s stack []

end GenLedger
