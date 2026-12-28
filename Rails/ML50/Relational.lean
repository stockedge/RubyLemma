import Init.Data.List.Sort.Lemmas

/-!
# ML50-13 Relational IR semantics

A small, executable relational core shared by the Ruby Relational IR:

* `Truth` is SQL three-valued logic; `WHERE` keeps only TRUE.
* `keep` is bag-preserving filtering: duplicate rows remain duplicated.
* ordering is proved to be a bag permutation, so ORDER BY cannot change the
  relational result.
* `SqlValue` models NULL and the `NULL = NULL -> UNKNOWN` rule.

The module does not model a DBMS planner, collations, indexes, or any specific
SQL dialect. Dialect tags and real SQLite/PostgreSQL observations stay in the
Ruby fixture/report.
-/

namespace Rails.ML50.Relational

inductive Truth where
  | t
  | f
  | u
  deriving DecidableEq, Repr

namespace Truth

def not : Truth -> Truth
  | .t => .f
  | .f => .t
  | .u => .u

def complement {α : Type} (predicate : α -> Truth) : α -> Truth :=
  fun row => Truth.not (predicate row)

def and : Truth -> Truth -> Truth
  | .f, _ => .f
  | _, .f => .f
  | .t, .t => .t
  | _, _ => .u

def or : Truth -> Truth -> Truth
  | .t, _ => .t
  | _, .t => .t
  | .f, .f => .f
  | _, _ => .u

theorem not_unknown : not .u = .u := rfl

theorem not_not (value : Truth) : not (not value) = value := by
  cases value <;> rfl

theorem and_false_left (value : Truth) : and .f value = .f := by
  cases value <;> rfl

theorem and_false_right (value : Truth) : and value .f = .f := by
  cases value <;> rfl

theorem and_unknown_true : and .u .t = .u := rfl

theorem and_unknown_false : and .u .f = .f := rfl

theorem or_true_left (value : Truth) : or .t value = .t := by
  cases value <;> rfl

theorem or_unknown_true : or .u .t = .t := rfl

theorem or_unknown_false : or .u .f = .u := rfl

theorem and_comm (left right : Truth) : and left right = and right left := by
  cases left <;> cases right <;> rfl

theorem or_comm (left right : Truth) : or left right = or right left := by
  cases left <;> cases right <;> rfl

end Truth

/-- A bag is represented by its list of rows. Duplicates are significant. -/
abbrev Bag (α : Type) := List α

/-- WHERE semantics: retain a row exactly when the predicate is TRUE. FALSE and
    UNKNOWN rows are both excluded, but they remain distinguishable in `Truth`. -/
def keep {α : Type} (predicate : α -> Truth) : Bag α -> Bag α
  | [] => []
  | row :: rows =>
      match predicate row with
      | .t => row :: keep predicate rows
      | .f => keep predicate rows
      | .u => keep predicate rows

theorem keep_true_all {α : Type} (rows : Bag α) :
    keep (fun _ => Truth.t) rows = rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [keep, ih]

theorem keep_false_all {α : Type} (rows : Bag α) :
    keep (fun _ => Truth.f) rows = [] := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [keep, ih]

theorem keep_append {α : Type} (predicate : α -> Truth) (left right : Bag α) :
    keep predicate (left ++ right) = keep predicate left ++ keep predicate right := by
  induction left with
  | nil => rfl
  | cons row rows ih =>
      cases h : predicate row <;> simp [keep, h, ih]

theorem keep_comp {α : Type} (first second : α -> Truth) (rows : Bag α) :
    keep second (keep first rows) =
      keep (fun row => Truth.and (first row) (second row)) rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      cases hFirst : first row <;> cases hSecond : second row <;>
        simp [keep, hFirst, hSecond, Truth.and, ih]

/-- Count the rows whose predicate has one specific three-valued result. This
    gives the correct partition for SQL WHERE: TRUE, FALSE, and UNKNOWN are
    three distinct outcomes, not a two-valued complement. -/
def countTruth {α : Type} (target : Truth) (predicate : α -> Truth) (rows : Bag α) : Nat :=
  (keep (fun row => if predicate row = target then Truth.t else Truth.f) rows).length

/-- Every row contributes to exactly one of TRUE, FALSE, or UNKNOWN. This is the
    cardinality basis for COUNT(*) and for the three-valued WHERE semantics. -/
theorem three_valued_partition {α : Type} (predicate : α -> Truth) (rows : Bag α) :
    countTruth Truth.t predicate rows + countTruth Truth.f predicate rows +
      countTruth Truth.u predicate rows = rows.length := by
  induction rows with
  | nil => simp [countTruth, keep]
  | cons row rows ih =>
      cases h : predicate row <;>
        simp [countTruth, keep, h] at ih ⊢ <;> omega

theorem keep_length_le {α : Type} (predicate : α -> Truth) (rows : Bag α) :
    (keep predicate rows).length <= rows.length := by
  induction rows with
  | nil => simp [keep]
  | cons row rows ih =>
      cases h : predicate row <;> simp [keep, h] <;> omega

theorem project_length {α β : Type} (project : α -> β) (rows : Bag α) :
    (rows.map project).length = rows.length := by
  simp

theorem order_reverse_is_bag_permutation {α : Type} (rows : Bag α) :
    (rows.reverse).Perm rows :=
  List.reverse_perm rows

/-- A deterministic sort is also a bag permutation; this is the semantic reason
    ORDER BY may change the display order but not the multiset of rows. -/
theorem order_sort_is_bag_permutation {α : Type} (rows : Bag α) (le : α -> α -> Bool) :
    (rows.mergeSort le).Perm rows :=
  List.mergeSort_perm rows le

/-- Aggregation does not manufacture rows: the projected row count equals the
    source-row count before grouping. -/
def countRows {α : Type} : Bag α -> Nat
  | [] => 0
  | _ :: rows => countRows rows + 1

theorem countRows_eq_length {α : Type} (rows : Bag α) :
    countRows rows = rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [countRows, ih]

theorem countRows_append {α : Type} (left right : Bag α) :
    countRows (left ++ right) = countRows left + countRows right := by
  induction left with
  | nil => simp [countRows]
  | cons row rows ih =>
      simp [countRows, ih]
      omega

inductive SqlValue where
  | null
  | int (value : Nat)
  | text (value : String)
  deriving DecidableEq, Repr

namespace SqlValue

def isNull : SqlValue -> Bool
  | .null => true
  | _ => false

/-- SQL equality. NULL compared with anything is UNKNOWN, including NULL = NULL. -/
def eq : SqlValue -> SqlValue -> Truth
  | .null, _ => .u
  | _, .null => .u
  | .int left, .int right => if left = right then .t else .f
  | .text left, .text right => if left = right then .t else .f
  | _, _ => .f

theorem null_eq_null_unknown : eq .null .null = .u := rfl

theorem null_eq_int_unknown (value : Nat) : eq .null (.int value) = .u := rfl

theorem int_eq_refl (value : Nat) : eq (.int value) (.int value) = .t := by
  simp [eq]

end SqlValue

/-- A duplicate row is preserved by a bag filter. -/
theorem duplicate_rows_preserved :
    keep (fun value => SqlValue.eq value (.int 1))
      [SqlValue.int 1, SqlValue.int 1] =
      [SqlValue.int 1, SqlValue.int 1] := by
  decide

/-- A NULL equality predicate excludes the row from WHERE. -/
theorem null_row_excluded :
    keep (fun value => SqlValue.eq value .null) [SqlValue.null] = [] := by
  decide

/-- A NULL comparison is UNKNOWN, not FALSE; the complement still excludes it,
    which is why COUNT(NULL predicate) does not double-count. -/
theorem null_unknown_not_true :
    Truth.not (SqlValue.eq .null .null) = .u := rfl

/-- The nullable key column of the ML50 fixture. -/
def fixtureKeys : List (Option String) :=
  [some "key-a", none, some "key-b", some "key-c"]

def keyNotEqualsA : Option String -> Truth
  | none => .u
  | some value => if value = "key-a" then .f else .t

/-- Concrete three-valued filter corresponding to
    `WHERE request_key <> 'key-a'`: the NULL row is excluded as UNKNOWN. -/
theorem fixture_not_equals_a_count :
    (keep keyNotEqualsA fixtureKeys).length = 2 := by
  decide

/-- Concrete inner-join cardinality for the fixture rows. -/
def fixtureEmployees : List (Nat × Nat) :=
  [(1, 10), (2, 12)]

def fixtureRequests : List (Nat × Nat) :=
  [(1, 1), (2, 1), (3, 2), (4, 1)]

def joinEmployee : List (Nat × Nat × Nat) :=
  (fixtureRequests.filter fun request => request.2 = 1).flatMap fun request =>
    match request with
    | (requestId, employeeId) =>
        fixtureEmployees.filterMap fun employee =>
          match employee with
          | (id, annualTotal) =>
              if id = employeeId then some (requestId, employeeId, annualTotal) else none

theorem fixture_join_count : joinEmployee.length = 3 := by
  decide

theorem fixture_join_rows :
    joinEmployee = [(1, 1, 10), (2, 1, 10), (4, 1, 10)] := by
  decide

end Rails.ML50.Relational
