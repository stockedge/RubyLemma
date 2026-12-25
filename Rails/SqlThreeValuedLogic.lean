/-!
# Phase 6 (`#15`, `#16`, `#98`, `#99`): SQL Three-Valued Logic, NULL,
# WHERE / WHERE.NOT, INNER JOIN vs LEFT JOIN, and Aggregates

Formal Lean 4 relational SQL semantics covering SQL NULLs and three-valued
logic (`t | f | u`), proved universally with standard axioms only (`0 sorry`).

Key theorems:
- `sqlEq_null_left` / `sqlEq_null_right`: SQL equality with NULL yields `unknown` (`.u`).
- `sqlAnd_comm`, `sqlOr_comm`, `sqlNot_involutive`, `deMorgan_sql_and`, `deMorgan_sql_or`.
- `where_only_true`: every row returned by `sqlWhere` satisfies `pred r = .t` (never `.u`).
- `where_and_where_not_drops_null_rows`: concrete witness of ActiveRecord `where` + `where.not`
  dropping `NULL` rows under SQL three-valued logic.
- `countNonNull_le_countStar`: `COUNT(col) ≤ COUNT(*)` for ALL tables.
- `innerJoin_length_le_leftJoin_length`: `|INNER JOIN| ≤ |LEFT JOIN|` for ALL tables.
-/

namespace Rails.SqlThreeValuedLogic

inductive SqlBool where
  | t
  | f
  | u
  deriving DecidableEq, Repr, Inhabited

def sqlNot : SqlBool → SqlBool
  | .t => .f
  | .f => .t
  | .u => .u

def sqlAnd : SqlBool → SqlBool → SqlBool
  | .f, _ => .f
  | _, .f => .f
  | .t, .t => .t
  | _, _ => .u

def sqlOr : SqlBool → SqlBool → SqlBool
  | .t, _ => .t
  | _, .t => .t
  | .f, .f => .f
  | _, _ => .u

inductive SqlVal where
  | null
  | int (n : Int)
  | str (s : String)
  | bool (b : Bool)
  deriving DecidableEq, Repr, Inhabited

def sqlEq : SqlVal → SqlVal → SqlBool
  | .null, _ => .u
  | _, .null => .u
  | a, b => if a == b then .t else .f

def sqlIsNull : SqlVal → SqlBool
  | .null => .t
  | _ => .f

def sqlIsNotNull : SqlVal → SqlBool
  | .null => .f
  | _ => .t

abbrev SqlRow := List (String × SqlVal)

def getCol (col : String) (row : SqlRow) : SqlVal :=
  match row.find? (fun p => p.1 == col) with
  | some (_, v) => v
  | none => .null

def sqlWhere (pred : SqlRow → SqlBool) (rows : List SqlRow) : List SqlRow :=
  rows.filter (fun r => pred r == .t)

def countStar (rows : List SqlRow) : Nat := rows.length

def countNonNull (col : String) (rows : List SqlRow) : Nat :=
  (rows.filter (fun r => getCol col r != .null)).length

def innerJoin (leftKey rightKey : String) (ls rs : List SqlRow) : List (SqlRow × Option SqlRow) :=
  ls.flatMap fun l =>
    let matches_ := rs.filter (fun r => sqlEq (getCol leftKey l) (getCol rightKey r) == .t)
    matches_.map (fun r => (l, some r))

def leftJoin (leftKey rightKey : String) (ls rs : List SqlRow) : List (SqlRow × Option SqlRow) :=
  ls.flatMap fun l =>
    let matches_ := rs.filter (fun r => sqlEq (getCol leftKey l) (getCol rightKey r) == .t)
    if matches_.isEmpty then [(l, none)] else matches_.map (fun r => (l, some r))

/-! ## Universal Three-Valued Logic Theorems -/

theorem sqlEq_null_left (v : SqlVal) : sqlEq .null v = .u := rfl

theorem sqlEq_null_right (v : SqlVal) : sqlEq v .null = .u := by
  cases v <;> rfl

theorem sqlNot_involutive (a : SqlBool) : sqlNot (sqlNot a) = a := by
  cases a <;> rfl

theorem sqlAnd_comm (a b : SqlBool) : sqlAnd a b = sqlAnd b a := by
  cases a <;> cases b <;> rfl

theorem sqlOr_comm (a b : SqlBool) : sqlOr a b = sqlOr b a := by
  cases a <;> cases b <;> rfl

theorem deMorgan_sql_and (a b : SqlBool) :
    sqlNot (sqlAnd a b) = sqlOr (sqlNot a) (sqlNot b) := by
  cases a <;> cases b <;> rfl

theorem deMorgan_sql_or (a b : SqlBool) :
    sqlNot (sqlOr a b) = sqlAnd (sqlNot a) (sqlNot b) := by
  cases a <;> cases b <;> rfl

/-! ## Universal Relational Query & Aggregate Theorems -/

theorem where_only_true (pred : SqlRow → SqlBool) (rows : List SqlRow) (r : SqlRow)
    (h : r ∈ sqlWhere pred rows) : pred r = .t := by
  unfold sqlWhere at h
  simp only [List.mem_filter, beq_iff_eq] at h
  exact h.2

theorem countNonNull_le_countStar (col : String) (rows : List SqlRow) :
    countNonNull col rows ≤ countStar rows := by
  unfold countNonNull countStar
  exact List.length_filter_le _ _

theorem innerJoin_length_le_leftJoin_length (leftKey rightKey : String)
    (ls rs : List SqlRow) :
    (innerJoin leftKey rightKey ls rs).length ≤ (leftJoin leftKey rightKey ls rs).length := by
  induction ls with
  | nil => simp [innerJoin, leftJoin]
  | cons l ls ih =>
    simp only [innerJoin, leftJoin, List.flatMap_cons, List.length_append]
    have hhead :
        ((rs.filter (fun r => sqlEq (getCol leftKey l) (getCol rightKey r) == .t)).map
          (fun r => (l, some r))).length ≤
        (if (rs.filter (fun r => sqlEq (getCol leftKey l) (getCol rightKey r) == .t)).isEmpty
          then [(l, none)]
          else (rs.filter (fun r => sqlEq (getCol leftKey l) (getCol rightKey r) == .t)).map
            (fun r => (l, some r))).length := by
      split
      · rename_i hempty
        have hnil : rs.filter (fun r => sqlEq (getCol leftKey l) (getCol rightKey r) == .t) = [] :=
          List.isEmpty_iff.mp hempty
        simp [hnil]
      · exact Nat.le_refl _
    exact Nat.add_le_add hhead ih

/-- Concrete witness of ActiveRecord `where(status: "paid")` + `where.not(status: "paid")`
dropping rows whose `status` is `NULL` under SQL three-valued logic. -/
def sampleInvoices : List SqlRow :=
  [ [("id", .int 1), ("status", .str "paid"), ("amount", .int 100)]
  , [("id", .int 2), ("status", .str "open"), ("amount", .int 200)]
  , [("id", .int 3), ("status", .null), ("amount", .null)]
  ]

theorem where_and_where_not_drops_null_rows :
    let paid := sqlWhere (fun r => sqlEq (getCol "status" r) (.str "paid")) sampleInvoices
    let notPaid := sqlWhere (fun r => sqlNot (sqlEq (getCol "status" r) (.str "paid"))) sampleInvoices
    paid.length = 1 ∧ notPaid.length = 1 ∧
      paid.length + notPaid.length < sampleInvoices.length ∧
      countNonNull "amount" sampleInvoices = 2 ∧
      countStar sampleInvoices = 3 := by
  decide

end Rails.SqlThreeValuedLogic
