import ML50.ExtendedIR

namespace ML50.ExtendedIR.Relational

abbrev Cell := Option Int

def equal : Cell → Cell → SqlBool
  | some x, some y => if x = y then .sqlTrue else .sqlFalse
  | _, _ => .sqlNull

def negated : SqlBool → SqlBool
  | .sqlTrue => .sqlFalse
  | .sqlFalse => .sqlTrue
  | .sqlNull => .sqlNull

def accepted : SqlBool → Bool
  | .sqlTrue => true
  | _ => false

theorem where_and (a b : SqlBool) :
    accepted (sqlAnd a b) = (accepted a && accepted b) := by
  cases a <;> cases b <;> rfl

theorem unknown_not_selected (x : Cell) :
    accepted (equal none x) = false ∧ accepted (negated (equal none x)) = false := by
  cases x <;> exact ⟨rfl, rfl⟩

structure Item where
  id : Nat
  key : Cell
  amount : Cell
  deriving Repr, DecidableEq, BEq

structure Tag where
  id : Nat
  key : Cell
  deriving Repr, DecidableEq, BEq

abbrev Joined := Item × Tag

/-- SQL bags retain multiplicity. Filtering the Cartesian product gives
    the specification of an inner equijoin with a left-only predicate. -/
def spec (p : Item → SqlBool) (items : List Item) (tags : List Tag) :=
  (items.flatMap fun i => tags.map fun t => (i, t)).filter fun row =>
    accepted (sqlAnd (equal row.1.key row.2.key) (p row.1))

def nested (p : Item → SqlBool) (items : List Item) (tags : List Tag) :=
  (items.filter fun i => accepted (p i)).flatMap fun i =>
    (tags.filter fun t => accepted (equal i.key t.key)).map fun t => (i, t)

private theorem one_item (p : Item → SqlBool) (i : Item) (tags : List Tag) :
    ((tags.map fun t => (i, t)).filter fun r =>
      accepted (sqlAnd (equal r.1.key r.2.key) (p r.1))) =
    if accepted (p i) then
      (tags.filter fun t => accepted (equal i.key t.key)).map fun t => (i,t)
    else [] := by
  induction tags with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.filter_cons, ih]
    cases h : accepted (p i) <;> cases he : accepted (equal i.key t.key) <;>
      simp [where_and, h, he]

theorem pushdown (p : Item → SqlBool) (items : List Item) (tags : List Tag) :
    spec p items tags = nested p items tags := by
  unfold spec nested
  rw [List.filter_flatMap]
  induction items with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons, ih, one_item]
    cases h : accepted (p i) <;> simp [h]

def lessEqual (a b : Joined) : Bool :=
  let ids := decide (a.1.id < b.1.id ∨ (a.1.id = b.1.id ∧ a.2.id ≤ b.2.id))
  match a.1.amount, b.1.amount with
  | none, none => ids
  | none, some _ => true
  | some _, none => false
  | some x, some y => decide (x < y) || (x == y && ids)

def ordered (rows : List Joined) := rows.mergeSort lessEqual

theorem sorted (rows : List Joined) :
    (ordered rows).Pairwise (fun a b => lessEqual a b = true) := by
  apply List.pairwise_mergeSort
  · intro a b c
    cases ha : a.1.amount <;> cases hb : b.1.amount <;> cases hc : c.1.amount <;>
      simp [lessEqual, ha, hb, hc] <;> omega
  · intro a b
    cases ha : a.1.amount <;> cases hb : b.1.amount <;>
      simp [lessEqual, ha, hb] <;> omega

theorem order_preserves_bag (rows : List Joined) (row : Joined) :
    (ordered rows).count row = rows.count row :=
  (List.mergeSort_perm rows lessEqual).count_eq row

structure Summary where
  countAll : Nat
  countAmount : Nat
  total : Cell
  deriving DecidableEq, Repr

def aggregate (rows : List Joined) : Summary :=
  let values := rows.filterMap fun r => r.1.amount
  ⟨rows.length, values.length, if values.isEmpty then none else some values.sum⟩

theorem empty_aggregate : aggregate [] = ⟨0, 0, none⟩ := rfl

theorem aggregate_perm {xs ys : List Joined} (h : xs.Perm ys) :
    aggregate xs = aggregate ys := by
  have hsum {as bs : List Int} (perm : as.Perm bs) : as.sum = bs.sum := by
    induction perm with
    | nil => rfl
    | cons a _ ih => simp [ih]
    | swap a b rest => simp; omega
    | trans _ _ ih jh => exact ih.trans jh
  have values := h.filterMap (fun r => r.1.amount)
  unfold aggregate
  simp only [h.length_eq, values.length_eq, values.isEmpty_eq, hsum values]

theorem query_preservation (p : Item → SqlBool) (items : List Item) (tags : List Tag) :
    (ordered (spec p items tags), aggregate (spec p items tags)) =
    (ordered (nested p items tags), aggregate (nested p items tags)) := by
  rw [pushdown]

end ML50.ExtendedIR.Relational
