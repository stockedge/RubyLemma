import Std

namespace ThreadHandlers

-- A region emits scheduler instructions and may leave a pending exception.
structure Outcome (Op : Type) where
  code : List Op
  pending : Option String

variable {Op : Type}
abbrev Clause (Op : Type) := (String → Bool) × (String → Outcome Op)

def select (err : String) : List (Clause Op) → Outcome Op
  | [] => ⟨[], some err⟩
  | (accepts, handler) :: tail =>
    if accepts err then handler err else select err tail

def protect (body : Outcome Op) (clauses : List (Clause Op)) (otherwise : Outcome Op)
    (cleanup : Option String → Outcome Op) : Outcome Op :=
  let next := match body.pending with
    | none => otherwise
    | some err => select err clauses
  let last := cleanup next.pending
  ⟨body.code ++ next.code ++ last.code, last.pending.or next.pending⟩

theorem skipMisses (err : String) (before after : List (Clause Op))
    (miss : ∀ c ∈ before, c.1 err = false) :
    select err (before ++ after) = select err after := by
  induction before with
  | nil => rfl
  | cons c tail ih =>
    simp only [List.cons_append, select, miss c (by simp), Bool.false_eq_true, ↓reduceIte]
    exact ih (fun d hd => miss d (by simp [hd]))

theorem firstMatch (code : List Op) (err : String) (before after : List (Clause Op))
    (c : Clause Op) (otherwise : Outcome Op) (cleanup : Option String → Outcome Op)
    (miss : ∀ d ∈ before, d.1 err = false) (hit : c.1 err = true) :
    protect ⟨code, some err⟩ (before ++ c :: after) otherwise cleanup =
      let handler := c.2 err
      let last := cleanup handler.pending
      ⟨code ++ handler.code ++ last.code, last.pending.or handler.pending⟩ := by
  simp [protect, skipMisses err before _ miss, select, hit]

theorem normalElse (code : List Op) (clauses : List (Clause Op))
    (otherwise : Outcome Op) (cleanup : Option String → Outcome Op) :
    protect ⟨code, none⟩ clauses otherwise cleanup =
      let last := cleanup otherwise.pending
      ⟨code ++ otherwise.code ++ last.code, last.pending.or otherwise.pending⟩ := by
  rfl

theorem ensureOverrides (body : Outcome Op) (clauses : List (Clause Op))
    (otherwise : Outcome Op) (cleanup : Option String → Outcome Op) (err : String)
    (raises : ∀ pending, (cleanup pending).pending = some err) :
    (protect body clauses otherwise cleanup).pending = some err := by
  simp [protect, raises, Option.or]

theorem unmatchedRethrows (code : List Op) (err : String) (clauses : List (Clause Op))
    (otherwise : Outcome Op) (cleanup : Option String → Outcome Op)
    (miss : ∀ c ∈ clauses, c.1 err = false) (normal : (cleanup (some err)).pending = none) :
    protect ⟨code, some err⟩ clauses otherwise cleanup =
      ⟨code ++ (cleanup (some err)).code, some err⟩ := by
  have h := skipMisses err clauses [] miss
  simp only [List.append_nil, select] at h
  simp [protect, h, normal, Option.or]

/-- A rescue handler that raises a new fault bypasses its remaining sibling
clauses, and the cleanup (`ensure`) receives that new pending fault. -/
theorem rescueNewFaultBypassesSiblings
    (code : List Op) (err fault : String)
    (before after : List (Clause Op))
    (clause : Clause Op) (otherwise : Outcome Op)
    (cleanup : Option String → Outcome Op)
    (miss : ∀ c ∈ before, c.1 err = false)
    (hit : clause.1 err = true)
    (handlerFault : (clause.2 err).pending = some fault) :
    protect ⟨code, some err⟩ (before ++ clause :: after) otherwise cleanup =
      let handled := clause.2 err
      let ensured := cleanup (some fault)
      ⟨code ++ handled.code ++ ensured.code,
        ensured.pending.or (some fault)⟩ := by
  rw [firstMatch code err before after clause otherwise cleanup miss hit]
  dsimp only
  rw [handlerFault]

/-- If `ensure` completes normally, the new fault from `rescue` remains
pending after cleanup. -/
theorem rescueNewFaultSurvivesEnsuring
    (code : List Op) (err fault : String)
    (before after : List (Clause Op))
    (clause : Clause Op) (otherwise : Outcome Op)
    (cleanup : Option String → Outcome Op)
    (miss : ∀ c ∈ before, c.1 err = false)
    (hit : clause.1 err = true)
    (handlerFault : (clause.2 err).pending = some fault)
    (cleanupOk : (cleanup (some fault)).pending = none) :
    protect ⟨code, some err⟩ (before ++ clause :: after) otherwise cleanup =
      let handled := clause.2 err
      let ensured := cleanup (some fault)
      ⟨code ++ handled.code ++ ensured.code, some fault⟩ := by
  rw [rescueNewFaultBypassesSiblings code err fault before after clause
        otherwise cleanup miss hit handlerFault]
  dsimp only
  rw [cleanupOk]
  rfl

/-- If `ensure` itself faults, its fault overrides the rescue fault. -/
theorem rescueNewFaultThenEnsureOverrides
    (code : List Op) (err fault cleanupFault : String)
    (before after : List (Clause Op))
    (clause : Clause Op) (otherwise : Outcome Op)
    (cleanup : Option String → Outcome Op)
    (miss : ∀ c ∈ before, c.1 err = false)
    (hit : clause.1 err = true)
    (handlerFault : (clause.2 err).pending = some fault)
    (cleanupFails : (cleanup (some fault)).pending = some cleanupFault) :
    (protect ⟨code, some err⟩ (before ++ clause :: after)
      otherwise cleanup).pending = some cleanupFault := by
  rw [rescueNewFaultBypassesSiblings code err fault before after clause
        otherwise cleanup miss hit handlerFault]
  dsimp only
  rw [cleanupFails]
  rfl

-- The lock encloses the whole inner region. Its release follows the inner
-- cleanup, even when that cleanup has replaced the original exception.
def synchronize (lock unlock : Op) (inner : Outcome Op) : Outcome Op :=
  ⟨[lock] ++ inner.code ++ [unlock], inner.pending⟩

theorem nestedInnerCleanupUnlockBeforeOuterRescue
    (lock unlock : Op) (body : Outcome Op) (innerClauses : List (Clause Op))
    (innerElse : Outcome Op) (innerCleanup : Option String → Outcome Op)
    (fault : String) (before after : List (Clause Op)) (handler : Clause Op)
    (outerElse : Outcome Op) (outerCleanup : Option String → Outcome Op)
    (failed : (protect body innerClauses innerElse innerCleanup).pending = some fault)
    (miss : ∀ c ∈ before, c.1 fault = false) (hit : handler.1 fault = true) :
    let inner := protect body innerClauses innerElse innerCleanup
    let handled := handler.2 fault
    let last := outerCleanup handled.pending
    protect (synchronize lock unlock inner) (before ++ handler :: after) outerElse outerCleanup =
      ⟨[lock] ++ inner.code ++ [unlock] ++ handled.code ++ last.code,
       last.pending.or handled.pending⟩ := by
  dsimp only [synchronize]
  rw [failed]
  exact firstMatch _ fault before after handler outerElse outerCleanup miss hit

end ThreadHandlers
