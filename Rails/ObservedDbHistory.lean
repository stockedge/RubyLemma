namespace DbHistory
abbrev Cells := List (Option Int)

def workersMatch (actors : List Nat) (links : List (Nat × Nat)) : Bool :=
  links.all fun (event,worker) => actors[event]? == some worker

theorem sameWorker (actors : List Nat) (links : List (Nat × Nat)) (event worker : Nat)
    (ok : workersMatch actors links = true) (member : (event,worker) ∈ links) :
    actors[event]? = some worker := by
  unfold workersMatch at ok
  exact eq_of_beq (List.all_eq_true.mp ok _ member)

inductive Op where
  | implicitStart (name : Nat) | deferSave (name : Nat) | deferUndo (name : Nat) | deferRelease (name : Nat)
  | deferStart | acquire | endPending | start | write | commit | rollback
  | savepoint (name : Nat) | rollbackTo (name : Nat) | release (name : Nat)
  | observe (event : Nat) (slot : Option Nat)

def agrees (observations : List (Option Int)) (cells : Cells) (event : Nat) (slot : Option Nat) : Bool :=
  match observations[event]?, slot with
  | none, _ => false
  | some _, none => true
  | some (some v), some i => cells[i]? == some (some v)
  | _, _ => false

abbrev Frames := List (Nat × Cells)

/-- Return the most recent matching frame, retaining it for ROLLBACK TO. -/
def seek (name : Nat) : Frames → Frames
  | [] => []
  | (n, cells) :: rest =>
    if n == name then (n, cells) :: rest else seek name rest

theorem seekNewest (name : Nat) (cells : Cells) (older : Frames) :
    seek name ((name,cells) :: older) = (name,cells) :: older := by simp [seek]

theorem seekRetained (name : Nat) (frames : Frames) :
    seek name (seek name frames) = seek name frames := by
  induction frames with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨id,cells⟩ := head
    by_cases h : id = name
    · subst id
      simp [seek]
    · simp [seek,h,ih]

def run (values : List (Option Int)) (width : Nat) (prev saved : Option Cells)
    (frames : Frames) : List (Op × Cells) → Bool
  | [] => saved.isNone && frames.isEmpty
  | (op, cells) :: tail =>
    let stable := prev.all (· == cells)
    cells.length == width &&
      match op with
      | .implicitStart _ | .deferSave _ | .deferUndo _ | .deferRelease _ => false
      | .deferStart | .acquire | .endPending => false
      | .start => stable && saved.isNone && frames.isEmpty &&
          run values width (some cells) (some cells) [] tail
      | .write => run values width (some cells) saved frames tail
      | .commit => stable && (saved.isSome || !frames.isEmpty) &&
          run values width (some cells) none [] tail
      | .rollback =>
        (saved.or (frames.getLast?.map Prod.snd)) == some cells &&
          run values width (some cells) none [] tail
      | .savepoint name => stable &&
          run values width (some cells) saved ((name,cells) :: frames) tail
      | .rollbackTo name =>
        let kept := seek name frames
        kept.head? == some (name,cells) && run values width (some cells) saved kept tail
      | .release name =>
        let kept := seek name frames
        stable && !kept.isEmpty && run values width (some cells) saved kept.tail tail
      | .observe event slot =>
        stable && agrees values cells event slot && run values width (some cells) saved frames tail

def check (values : List (Option Int)) (width : Nat) (prev saved : Option Cells) :=
  run values width prev saved []

theorem rollbackToRestores (values : List (Option Int)) (n name : Nat)
    (prev saved : Option Cells) (cells : Cells) (frames : Frames) (tail : List (Op × Cells))
    (ok : run values n prev saved frames ((.rollbackTo name,cells) :: tail) = true) :
    (seek name frames).head? = some (name,cells) ∧
    run values n (some cells) saved (seek name frames) tail = true := by
  simp [run] at ok
  exact ok.2


theorem releaseKeepsState (values : List (Option Int)) (n name : Nat)
    (prev : Cells) (saved : Option Cells) (cells : Cells) (frames : Frames) (tail : List (Op × Cells))
    (ok : run values n (some prev) saved frames ((.release name,cells) :: tail) = true) :
    prev = cells ∧ run values n (some cells) saved (seek name frames).tail tail = true := by
  simp [run] at ok
  exact ⟨ok.2.1.1,ok.2.2⟩

theorem rollbackRestores (values : List (Option Int)) (n : Nat) (prev saved : Option Cells) (cells : Cells)
    (tail : List (Op × Cells))
    (ok : check values n prev saved ((.rollback,cells) :: tail) = true) :
    saved = some cells := by
  simp [check,run] at ok
  exact ok.2.1

end DbHistory

namespace DbHistory

structure Session where
  view : Cells
  version : Nat
  explicitStart : Bool
  frames : Frames := []

structure Pending where
  explicitStart : Bool
  names : List Nat := []

def Pending.pin (tx : Pending) (cells : Cells) (version : Nat) : Session :=
  ⟨cells,version,tx.explicitStart,tx.names.map fun name => (name,cells)⟩

theorem pinFrames (tx : Pending) (cells : Cells) (version : Nat) (name : Nat) :
    seek name (tx.pin cells version).frames =
      (tx.names.dropWhile (· != name)).map (fun n => (n,cells)) := by
  simp only [Pending.pin]
  induction tx.names with
  | nil => rfl
  | cons n ns ih =>
    by_cases h : n = name
    · subst n; simp [seek]
    · simp [seek,h,ih]

structure Database where
  committed : Option Cells := none
  version : Nat := 0
  writer : Option Nat := none
  pending : List (Nat × Pending) := []
  active : List (Nat × Session) := []

def Database.waitFor (db : Database) (id : Nat) (tx : Pending) : Database :=
  { db with pending := (id,tx) :: db.pending.filter (fun p => p.1 != id) }

def Database.clearPending (db : Database) (id : Nat) : Database :=
  { db with pending := db.pending.filter (fun p => p.1 != id) }

def Database.put (db : Database) (id : Nat) (tx : Session) : Database :=
  { db with active := (id,tx) :: db.active.filter (fun p => p.1 != id) }

def Database.finish (db : Database) (id : Nat) (cells : Cells) (publish : Bool) : Database :=
  { committed := some cells, version := if publish then db.version + 1 else db.version,
    writer := if db.writer == some id then none else db.writer,
    pending := db.pending, active := db.active.filter (fun p => p.1 != id) }

def Database.visible (db : Database) (id : Nat) : Option Cells :=
  match db.active.lookup id with
  | some tx => some tx.view
  | none => db.committed

def Op.requiresPending : Op → Bool
  | .deferSave _ | .deferUndo _ | .deferRelease _ | .acquire | .endPending => true
  | _ => false

def step (values : List (Option Int)) (db : Database) (id : Nat) (op : Op)
    (cells : Cells) : Option Database := do
  let current := db.active.lookup id
  let stable := (db.visible id).all (· == cells)
  let known := { db with committed := db.committed.or (some cells) }
  let pending := db.pending.lookup id
  guard (pending.isSome == op.requiresPending)
  match op with
  | .deferStart =>
    guard (current.isNone && cells.isEmpty)
    return db.waitFor id ⟨true,[]⟩
  | .implicitStart name =>
    guard (current.isNone && cells.isEmpty)
    return db.waitFor id ⟨false,[name]⟩
  | .deferSave name =>
    let tx ← pending
    guard cells.isEmpty
    return db.waitFor id { tx with names := name :: tx.names }
  | .deferUndo name | .deferRelease name =>
    let tx ← pending
    let kept := tx.names.dropWhile (· != name)
    guard (cells.isEmpty && !kept.isEmpty)
    let names := if (match op with | .deferUndo _ => true | _ => false) then kept else kept.tail
    if names.isEmpty && !tx.explicitStart then return db.clearPending id
    return db.waitFor id { tx with names := names }
  | .endPending =>
    guard (current.isNone && stable)
    return known.clearPending id
  | .acquire =>
    guard (current.isNone && stable)
    let tx ← pending
    return (known.clearPending id).put id (tx.pin cells db.version)
  | .start =>
    guard (current.isNone && stable)
    return known.put id ⟨cells,db.version,true,[]⟩
  | .write =>
    guard (db.writer.all (· == id))
    match current with
    | none => return db.finish id cells true
    | some tx =>
      guard (tx.version == db.version)
      return ({ db with writer := some id } : Database).put id { tx with view := cells }
  | .commit | .rollback =>
    let tx ← current
    let publish := (match op with | .commit => true | _ => false) && db.writer == some id
    guard (if publish then tx.view == cells else db.committed == some cells)
    return db.finish id cells publish
  | .savepoint name =>
    guard stable
    let tx := current.getD ⟨cells,db.version,false,[]⟩
    return known.put id { tx with frames := (name,cells) :: tx.frames }
  | .rollbackTo name =>
    let tx ← current
    let kept := seek name tx.frames
    guard (kept.head? == some (name,cells))
    return db.put id { tx with view := cells, frames := kept }
  | .release name =>
    let tx ← current
    let kept := seek name tx.frames
    guard (!kept.isEmpty)
    if kept.tail.isEmpty && !tx.explicitStart then
      let publish := db.writer == some id
      guard (if publish then tx.view == cells else db.committed == some cells)
      return db.finish id cells publish
    guard stable
    return db.put id { tx with frames := kept.tail }
  | .observe event slot =>
    guard (stable && agrees values cells event slot)
    return known

def isolated (values : List (Option Int)) (width : Nat) (db : Database) :
    List (Nat × Op × Cells) → Bool
  | [] => db.active.isEmpty && db.writer.isNone && db.pending.isEmpty
  | (id,op,cells) :: tail =>
    (match op with
      | .implicitStart _ | .deferSave _ | .deferUndo _ | .deferRelease _ | .deferStart => cells.isEmpty
      | _ => cells.length == width) && match step values db id op cells with
      | none => false
      | some next => isolated values width next tail

theorem deferredNoRead (values : List (Option Int)) (db : Database) (id : Nat)
    (fresh : db.pending.lookup id = none) (inactive : db.active.lookup id = none) :
    step values db id .deferStart [] = some (db.waitFor id ⟨true,[]⟩) := by
  simp [step,Op.requiresPending, fresh, inactive, guard]

theorem acquireLatest (values : List (Option Int)) (db : Database) (id : Nat) (cells : Cells)
    (tx : Pending) (waiting : db.pending.lookup id = some tx) (inactive : db.active.lookup id = none)
    (committed : db.committed = some cells) :
    step values db id .acquire cells =
      some ((db.clearPending id).put id (tx.pin cells db.version)) := by
  simp [step,Op.requiresPending, waiting, inactive, Database.visible, committed, guard, Database.put, Database.clearPending]

theorem releaseLastPending (values : List (Option Int)) (db : Database) (id name : Nat)
    (explicitStart : Bool) (waiting : db.pending.lookup id = some ⟨explicitStart,[name]⟩) :
    step values db id (.deferRelease name) [] =
      some (if explicitStart then db.waitFor id ⟨true,[]⟩ else db.clearPending id) := by
  cases explicitStart <;> simp [step,Op.requiresPending,waiting,guard]

theorem uncommittedWrite (values : List (Option Int)) (db result : Database)
    (id : Nat) (tx : Session) (cells : Cells)
    (active : db.active.lookup id = some tx)
    (ok : step values db id .write cells = some result) :
    result.committed = db.committed ∧ result.writer = some id ∧ tx.version = db.version := by
  by_cases waiting : (db.pending.lookup id).isSome = true
  · simp [step,Op.requiresPending,waiting,guard] at ok; contradiction
  simp [step,Op.requiresPending,active,guard,waiting] at ok
  split at ok
  · split at ok
    · simp at ok
      subst result
      simp_all [Database.put]
    · contradiction
  · contradiction

theorem otherSnapshot (db : Database) (id other : Nat) (tx : Session) (h : other ≠ id) :
    (db.put id tx).active.lookup other = db.active.lookup other := by
  have ne : (other == id) = false := by simp [h]
  simp [Database.put, List.lookup, ne]
  induction db.active with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,v⟩ := p
    by_cases hk : k = id
    · subst k; simp [List.lookup, ne, ih]
    · have nk : (k != id) = true := by simp [hk]
      simp [List.lookup, nk, ih]

structure Span where
  first : Nat
  last : Nat
  fiber : Nat
  connection : Nat
  read : Bool

abbrev Timed := Nat × Nat × Op × Cells

/-- Replay only snapshots strictly before the SQL notification started. -/
def beforeSpan (values : List (Option Int)) (tick : Nat) (db : Database) :
    List Timed → Option Database
  | [] => some db
  | (t,id,op,cells) :: rest => do
    if tick ≤ t then return db
    let next ← step values db id op cells
    beforeSpan values tick next rest

def pinned (values : List (Option Int)) (events : List Timed) (s : Span) : Bool :=
  ((beforeSpan values s.first {} events).bind fun db => db.active.lookup s.connection).isSome

def compatible (values : List (Option Int)) (events : List Timed) (a b : Span) : Bool :=
  a.first < b.first && (a.last < b.first || a.fiber == b.fiber ||
    (a.connection != b.connection &&
      ((a.read && b.read) || (a.read && pinned values events a) ||
        (b.read && pinned values events b))))

def hasChange (events : List Timed) (s : Span) : Bool :=
  events.any fun (tick,id,op,_) =>
    s.first < tick && tick < s.last && s.connection == id &&
      match op with
      | .acquire | .observe _ _ => false
      | _ => true

def orderedSpans (values : List (Option Int)) (events : List Timed) : List Span → Bool
  | [] => true
  | s :: rest => s.first < s.last && (s.read != hasChange events s) &&
      rest.all (compatible values events s) &&
      orderedSpans values events rest

def checkOverlaps (values : List (Option Int)) (events : List Timed) (spans : List Span) : Bool :=
  orderedSpans values events spans && spans.all fun a =>
    spans.any fun b => a.fiber != b.fiber && a.first < b.last && b.first < a.last

theorem noHiddenChange (values : List (Option Int)) (events : List Timed) (s : Span)
    (rest : List Span) (ok : orderedSpans values events (s :: rest) = true)
    (read : s.read = true) : hasChange events s = false := by
  simp [orderedSpans,read] at ok
  exact ok.1.1.2

theorem overlapNeedsSnapshot (values : List (Option Int)) (events : List Timed) (a b : Span)
    (ok : compatible values events a b = true)
    (overlap : b.first ≤ a.last) (different : a.fiber ≠ b.fiber) (writer : b.read = false) :
    a.connection ≠ b.connection ∧ a.read = true ∧ pinned values events a = true := by
  simp [compatible, Nat.not_lt.mpr overlap, different, writer] at ok
  exact ok.2

theorem writerFirstNeedsSnapshot (values : List (Option Int)) (events : List Timed) (a b : Span)
    (ok : compatible values events a b = true)
    (overlap : b.first ≤ a.last) (different : a.fiber ≠ b.fiber) (writer : a.read = false) :
    a.connection ≠ b.connection ∧ b.read = true ∧ pinned values events b = true := by
  simp [compatible, Nat.not_lt.mpr overlap, different, writer] at ok
  exact ok.2

theorem checkedPair (values : List (Option Int)) (events : List Timed) (a b : Span)
    (rest : List Span) (ok : orderedSpans values events (a :: rest) = true)
    (member : b ∈ rest) : compatible values events a b = true := by
  simp only [orderedSpans, Bool.and_eq_true, List.all_eq_true] at ok
  exact ok.1.2 b member

section SnapshotStability

@[local simp] theorem waitFor_version (db : Database) (id : Nat) (tx : Pending) :
    (db.waitFor id tx).version = db.version := rfl

@[local simp] theorem clearPending_version (db : Database) (id : Nat) :
    (db.clearPending id).version = db.version := rfl

@[local simp] theorem put_version (db : Database) (id : Nat) (tx : Session) :
    (db.put id tx).version = db.version := rfl

@[local simp] theorem finish_version (db : Database) (id : Nat) (cells : Cells) (publish : Bool) :
    (db.finish id cells publish).version =
      if publish then db.version + 1 else db.version := rfl

theorem waitForOther (db : Database) (id other : Nat) (tx : Pending) :
    (db.waitFor id tx).active.lookup other = db.active.lookup other := by
  simp [Database.waitFor]

theorem clearPendingOther (db : Database) (id other : Nat) :
    (db.clearPending id).active.lookup other = db.active.lookup other := by
  simp [Database.clearPending]

theorem finishOther (db : Database) (id other : Nat) (cells : Cells) (publish : Bool)
    (h : other ≠ id) :
    (db.finish id cells publish).active.lookup other = db.active.lookup other := by
  have ne : (other == id) = false := by simp [h]
  simp [Database.finish]
  induction db.active with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,v⟩ := p
    by_cases hk : k = id
    · subst k
      simp [List.lookup, ne, ih]
    · have nk : (k != id) = true := by simp [hk]
      simp [List.lookup, nk, ih]

/-- Discharge the success conditions of each SQL transition once for both invariants. -/
theorem stepStability (values : List (Option Int)) (db result : Database) (id other : Nat)
    (op : Op) (cells : Cells) (h : other ≠ id) (ok : step values db id op cells = some result) :
    result.active.lookup other = db.active.lookup other ∧ db.version ≤ result.version := by
  cases op <;> simp only [step, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at ok
  all_goals
    repeat' first
      | (subst result; simp [otherSnapshot _ _ _ _ h, finishOther _ _ _ _ _ h,
          waitForOther, clearPendingOther] <;> split <;> omega)
      | simp only [Option.bind_eq_some_iff, Option.some.injEq] at ok
      | obtain ⟨_, _, ok⟩ := ok
      | split at ok

/-- A finite schedule in which only connections other than the reader run. -/
inductive ForeignSchedule (values : List (Option Int)) (reader : Nat) : Database → Database → Prop
  | idle (db) : ForeignSchedule values reader db db
  | next {db mid last id op cells} (different : reader ≠ id)
      (ok : step values db id op cells = some mid)
      (tail : ForeignSchedule values reader mid last) : ForeignSchedule values reader db last

theorem foreignStability {values : List (Option Int)} {reader : Nat} {db last : Database}
    (schedule : ForeignSchedule values reader db last) :
    last.active.lookup reader = db.active.lookup reader ∧ db.version ≤ last.version := by
  induction schedule with
  | idle => exact ⟨rfl,Nat.le_refl _⟩
  | next different ok _ ih =>
    obtain ⟨same,mono⟩ := stepStability _ _ _ _ _ _ _ different ok
    exact ⟨ih.1.trans same, Nat.le_trans mono ih.2⟩

theorem staleUpgradeRejected {values : List (Option Int)} {reader : Nat}
    {db last : Database} {tx : Session}
    (active : db.active.lookup reader = some tx) (fresh : tx.version = db.version)
    (schedule : ForeignSchedule values reader db last)
    (published : db.version < last.version) (cells : Cells) :
    last.visible reader = some tx.view ∧ step values last reader .write cells = none := by
  have pinned := (foreignStability schedule).1.trans active
  refine ⟨by simp [Database.visible, pinned], ?_⟩
  cases h : step values last reader .write cells with
  | none => rfl
  | some result =>
    have eq := (uncommittedWrite values last result reader tx cells pinned h).2.2
    omega

/-- Once a reader is stale, further steps by other connections cannot revive it. -/
theorem staleRemainsRejected {values : List (Option Int)} {reader : Nat}
    {db last : Database} {tx : Session}
    (active : db.active.lookup reader = some tx) (old : tx.version < db.version)
    (schedule : ForeignSchedule values reader db last) (cells : Cells) :
    step values last reader .write cells = none := by
  obtain ⟨same, monotone⟩ := foreignStability schedule
  cases h : step values last reader .write cells with
  | none => rfl
  | some result =>
    have eq := (uncommittedWrite values last result reader tx cells (same.trans active) h).2.2
    omega

end SnapshotStability
end DbHistory
