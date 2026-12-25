namespace Rails.PersistedUpdate

/-- Each cell stores the JSON encoding of a scalar database value. -/
abbrev Row := List (String × String)

def patch (changes : Row) (cell : String × String) : String × String :=
  (changes.find? (fun change => change.1 == cell.1)).getD cell

def expected (before changes : Row) (accepted : Bool) : Row :=
  if accepted then before.map (patch changes) else before

/-- A rejected transaction leaves both the target row and its row count intact. -/
def rollbackAgrees (before changes after restored : Row) (initialCount finalCount : Nat) : Bool :=
  expected before changes false == after && before == restored && initialCount == finalCount

theorem rollbackAgrees_iff (before changes after restored : Row) (n m : Nat) :
    rollbackAgrees before changes after restored n m = true ↔
      expected before changes false = after ∧ before = restored ∧ n = m := by
  simp [rollbackAgrees, and_assoc]

theorem rollback_preserves_row (before changes after restored : Row) (n m : Nat)
    (h : rollbackAgrees before changes after restored n m = true) :
    before = after ∧ before = restored := by
  rw [rollbackAgrees_iff] at h
  exact ⟨by simpa [expected] using h.1, h.2.1⟩

def agrees (before changes after restored : Row)
    (predicted saved : Bool) (initialCount finalCount : Nat) : Bool :=
  predicted == saved && expected before changes predicted == after &&
    before == restored && initialCount == finalCount

theorem agrees_iff (before changes after restored : Row)
    (predicted saved : Bool) (n m : Nat) :
    agrees before changes after restored predicted saved n m = true ↔
      predicted = saved ∧ expected before changes predicted = after ∧
      before = restored ∧ n = m := by
  simp [agrees, and_assoc]

theorem rejected_unchanged (before changes after restored : Row) (saved : Bool) (n m : Nat)
    (h : agrees before changes after restored false saved n m = true) :
    before = after ∧ before = restored := by
  rw [agrees_iff] at h
  exact ⟨h.2.1, h.2.2.1⟩

theorem unchanged_cell (changes : Row) (cell : String × String)
    (absent : ∀ change ∈ changes, change.1 ≠ cell.1) :
    patch changes cell = cell := by
  induction changes with
  | nil => rfl
  | cons head tail ih =>
    have ne := absent head List.mem_cons_self
    have rest := ih (fun c hc => absent c (List.mem_cons_of_mem _ hc))
    have different : (head.1 == cell.1) = false := by simp [ne]
    simpa [patch, List.find?, different] using rest

variable {Id Key : Type} [DecidableEq Id] [DecidableEq Key]

/-- The key includes any scope columns. Only rows participating in the
uniqueness check belong in the occupancy list. -/
def availableTo (occupied : List (Id × Key)) (owner : Id) (key : Key) : Bool :=
  occupied.all fun row => decide (row.2 = key → row.1 = owner)

theorem available_iff (occupied : List (Id × Key)) (owner : Id) (key : Key) :
    availableTo occupied owner key = true ↔
      ∀ row ∈ occupied, row.2 = key → row.1 = owner := by
  simp only [availableTo, List.all_eq_true, decide_eq_true_eq]

theorem own_row_irrelevant (occupied : List (Id × Key)) (owner : Id) (old key : Key) :
    availableTo ((owner, old) :: occupied) owner key = availableTo occupied owner key := by
  simp [availableTo]

theorem other_owner_rejected (occupied : List (Id × Key)) (owner other : Id) (key : Key)
    (taken : (other, key) ∈ occupied) (different : other ≠ owner) :
    availableTo occupied owner key = false := by
  cases h : availableTo occupied owner key with
  | false => rfl
  | true => exact False.elim (different ((available_iff occupied owner key).mp h (other, key) taken rfl))

/-- Each entry pairs a table name with a fingerprint of its other rows.
The database reader and fingerprint computation are external assumptions. -/
def framed (localMatch : Bool) (before after restored : Row) : Bool :=
  localMatch && before == after && before == restored

theorem framed_iff (localMatch : Bool) (before after restored : Row) :
    framed localMatch before after restored = true ↔
    localMatch = true ∧ before = after ∧ before = restored := by
  simp [framed, and_assoc]

theorem changed_table_refutes (localMatch : Bool) (before after restored : Row)
    (changed : before ≠ after) : framed localMatch before after restored = false := by
  cases h : framed localMatch before after restored with
  | false => rfl
  | true => exact False.elim (changed ((framed_iff _ _ _ _).mp h).2.1)

/-- Real commits have no restoration phase. -/
def committed (before changes after frameBefore frameAfter : Row)
    (predicted saved : Bool) (n m : Nat) : Bool :=
  predicted == saved && expected before changes predicted == after &&
    frameBefore == frameAfter && n == m

theorem committed_iff (before changes after frameBefore frameAfter : Row)
    (predicted saved : Bool) (n m : Nat) :
    committed before changes after frameBefore frameAfter predicted saved n m = true ↔
      predicted = saved ∧ expected before changes predicted = after ∧
      frameBefore = frameAfter ∧ n = m := by
  simp [committed, and_assoc]

end Rails.PersistedUpdate
