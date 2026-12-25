import ML50.ExtendedIR

namespace ML50.ExtendedIR.Sql

structure Member where
  role : Option Int
  active : SqlBool

structure Permission where
  role : Option Int
  allowed : SqlBool
  scope : String
  weight : Option Int

inductive JoinKey where | roleId deriving DecidableEq
inductive Aggregate where | countStar | countWeight | sumWeight deriving DecidableEq
inductive OrderingKey where | matchesDesc | resourceAscC deriving DecidableEq
structure Plan where
  key : JoinKey
  aggregates : List Aggregate
  order : List OrderingKey
  deriving DecidableEq

def checked : Plan := ⟨.roleId, [.countStar, .countWeight, .sumWeight], [.matchesDesc, .resourceAscC]⟩

def equalKey : Option Int → Option Int → SqlBool
  | some a, some b => if a = b then .sqlTrue else .sqlFalse
  | _, _ => .sqlNull

def keep (m : Member) (p : Permission) : Bool :=
  decide (sqlAnd (equalKey m.role p.role) (sqlAnd m.active p.allowed) = .sqlTrue)

theorem sql_and_true_iff (a b : SqlBool) :
    sqlAnd a b = .sqlTrue ↔ a = .sqlTrue ∧ b = .sqlTrue := by
  cases a <;> cases b <;> decide

theorem join_filter_correct (m : Member) (p : Permission) :
    keep m p = true ↔ m.role.isSome = true ∧ m.role = p.role ∧
      m.active = .sqlTrue ∧ p.allowed = .sqlTrue := by
  unfold keep
  rw [decide_eq_true_eq, sql_and_true_iff, sql_and_true_iff]
  cases h : m.role <;> cases g : p.role <;> simp [equalKey]

def bag (ms : List Member) (ps : List Permission) : List Permission :=
  ms.flatMap fun m => ps.filter (keep m)

theorem bag_append (xs ys : List Member) (ps : List Permission) :
    bag (xs ++ ys) ps = bag xs ps ++ bag ys ps := by simp [bag]

structure Summary where
  scope : String
  multiplicity : Nat
  known : Nat
  total : Option Int
  deriving DecidableEq, Repr

def addWeight (w acc : Option Int) : Option Int :=
  match w, acc with
  | none, x | x, none => x
  | some a, some b => some (a + b)

theorem sum_ignores_null (xs : List (Option Int)) :
    xs.foldr addWeight none =
      if (xs.filterMap id).isEmpty then none else some (xs.filterMap id).sum := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    rw [List.foldr_cons, ih]
    cases w <;> cases h : xs.filterMap id <;> simp [h, addWeight]

def summarize (key : String) (rows : List Permission) : Summary :=
  let ws := (rows.filter (fun p => p.scope == key)).map Permission.weight
  ⟨key, ws.length, (ws.filterMap id).length, ws.foldr addWeight none⟩

def before (a b : Summary) : Bool :=
  if a.multiplicity = b.multiplicity then decide (a.scope ≤ b.scope)
  else decide (a.multiplicity > b.multiplicity)

theorem tie_break (a b : Summary) (h : a.multiplicity = b.multiplicity) :
    before a b = true ↔ a.scope ≤ b.scope := by simp [before, h]

def groups (rows : List Permission) : List Summary :=
  ((rows.map Permission.scope).eraseDups.map (fun k => summarize k rows)).mergeSort before

def run (plan : Plan) (_ : plan = checked) (ms : List Member) (ps : List Permission) :=
  groups (bag ms ps)

def specification (ms : List Member) (ps : List Permission) : List Summary :=
  groups (ms.flatMap fun m => ps.filter fun p => decide
    (m.role.isSome = true ∧ m.role = p.role ∧ m.active = .sqlTrue ∧ p.allowed = .sqlTrue))

theorem permission_correct (plan : Plan) (h : plan = checked) (ms : List Member) (ps : List Permission) :
    run plan h ms ps = specification ms ps := by
  have eq (m : Member) (p : Permission) :
      keep m p = decide (m.role.isSome = true ∧ m.role = p.role ∧
        m.active = .sqlTrue ∧ p.allowed = .sqlTrue) := by
    rw [Bool.eq_iff_iff, join_filter_correct, decide_eq_true_eq]
  unfold run specification bag
  congr 1
  exact congrArg (fun f => ms.flatMap f) (funext fun m => congrArg (fun f => ps.filter f) (funext (eq m)))

def aggregateSql : Aggregate → String
  | .countStar => "count(*) AS matches"
  | .countWeight => "count(g.weight) AS known"
  | .sumWeight => "sum(g.weight::integer) AS total"

def orderSql : OrderingKey → String
  | .matchesDesc => "2 DESC"
  | .resourceAscC => "1 ASC"

def emit (plan : Plan) (_ : plan = checked) : String :=
  "SELECT g.scope COLLATE \"C\" AS resource, " ++
  String.intercalate ", " (plan.aggregates.map aggregateSql) ++
  " FROM permission AS g INNER JOIN membership AS u " ++
  "ON g.role_id::integer = u.role_id::integer WHERE g.allowed IS TRUE AND u.active IS TRUE " ++
  "GROUP BY 1 ORDER BY " ++ String.intercalate ", " (plan.order.map orderSql) ++ ";"

end ML50.ExtendedIR.Sql
