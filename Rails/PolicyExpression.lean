/-!
# 権限述語の真偽値式の意味論と等価性

Ruby 側（`lib/rails_formal/policy_expression.rb`）が扱う Quint の部分集合を、Lean に深く埋め込む。
評価器 `eval` は Ruby の評価器と同じ振る舞いを持つ独立した実装で、型の合わない式・未束縛の変数は `none`（Ruby では
`EvaluationError`）になる。and / or は Ruby と同じく左から短絡する。

ここで証明すること:
* `evalBool_not_not` など、評価器の意味論そのものについての性質。
* `evalBool_eq_propEval`: 原子命題がすべて真偽値に評価できるなら、式の値は原子の値だけで決まる命題論理の値に一致する。
  これにより「原子を独立な真偽値とみなした等価性」を、評価器の意味論についての等価性（原子が評価できる環境のすべて）へ持ち上げられる。
* `evalBool_equiv_of_propEval_equiv`: 上の帰結。命題論理で等価な 2 式は、原子が評価できるすべての環境で同じ値を返す。

証明しないこと: Quint 自体の意味論との対応（`eval` は Quint の評価器を写した定義であって、Quint から導いたものではない）。
-/
namespace Rails.PolicyExpression

inductive Value where
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | intSet (xs : List Int)
  | strSet (xs : List String)
  | boolSet (xs : List Bool)
  deriving DecidableEq, Repr

inductive CompareOp where
  | eq | ne | gt | ge | lt | le
  deriving DecidableEq, Repr

inductive Expr where
  | var (name : String)
  | lit (value : Value)
  | not (operand : Expr)
  | and (left right : Expr)
  | or (left right : Expr)
  | cmp (op : CompareOp) (left right : Expr)
  | contains (collection element : Expr)
  | size (collection : Expr)
  deriving DecidableEq, Repr, Inhabited

abbrev Env := String → Option Value

def Value.asBool : Value → Option Bool
  | .bool b => some b
  | _ => none

def Value.asInt : Value → Option Int
  | .int n => some n
  | _ => none

/-- 外延的（順序・重複を無視する）リスト等価性。Ruby の `Set#==` に対応する。 -/
def listExtEq {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (fun x => decide (x ∈ ys)) && ys.all (fun y => decide (y ∈ xs))

theorem listExtEq_eq_true_iff {α : Type} [DecidableEq α] {xs ys : List α} :
    listExtEq xs ys = true ↔ ∀ x, x ∈ xs ↔ x ∈ ys := by
  simp only [listExtEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hxy, hyx⟩ x
    exact ⟨hxy x, hyx x⟩
  · intro h
    exact ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

theorem listExtEq_self {α : Type} [DecidableEq α] (xs : List α) :
    listExtEq xs xs = true := by
  rw [listExtEq_eq_true_iff]
  simp

theorem listExtEq_comm {α : Type} [DecidableEq α] (xs ys : List α) :
    listExtEq xs ys = listExtEq ys xs := by
  simp only [listExtEq, Bool.and_comm]

/-- Removing duplicates preserves extensional equality. This is the sense in which
`Value.normalize` is a duplicate-free representation of the same set. -/
theorem listExtEq_eraseDups {α : Type} [DecidableEq α] (xs ys : List α) :
    listExtEq xs.eraseDups ys.eraseDups = listExtEq xs ys := by
  rw [Bool.eq_iff_iff, listExtEq_eq_true_iff, listExtEq_eq_true_iff]
  simp [List.mem_eraseDups]

/-- 値の外延的等価性。集合は順序・重複を無視し、スカラーは構成的等価性。 -/
def Value.extEq : Value → Value → Bool
  | .intSet xs, .intSet ys => listExtEq xs ys
  | .strSet xs, .strSet ys => listExtEq xs ys
  | .boolSet xs, .boolSet ys => listExtEq xs ys
  | left, right => decide (left = right)

/-- Ruby の Set と同じ外延的集合としての値。重複を落としたリストで表す。 -/
def Value.normalize : Value → Value
  | .intSet xs => .intSet xs.eraseDups
  | .strSet xs => .strSet xs.eraseDups
  | .boolSet xs => .boolSet xs.eraseDups
  | value => value

/-- 集合どうしの `==` / `!=` は Ruby 側の Set と同じ外延的等価性。順序と重複は無視する。 -/
def evalCompare (op : CompareOp) (left right : Value) : Option Bool :=
  match op with
  | .eq => some (left.extEq right)
  | .ne => some (!left.extEq right)
  | .gt => do let a ← left.asInt; let b ← right.asInt; pure (decide (a > b))
  | .ge => do let a ← left.asInt; let b ← right.asInt; pure (decide (a ≥ b))
  | .lt => do let a ← left.asInt; let b ← right.asInt; pure (decide (a < b))
  | .le => do let a ← left.asInt; let b ← right.asInt; pure (decide (a ≤ b))

def evalContains : Value → Value → Option Bool
  | .intSet xs, .int n => some (decide (n ∈ xs))
  | .strSet xs, .str s => some (decide (s ∈ xs))
  | .boolSet xs, .bool b => some (decide (b ∈ xs))
  | _, _ => none

/-- 集合のサイズは Ruby の `Set#size` と同じく重複を数えない。 -/
def evalSize : Value → Option Int
  | .intSet xs => some xs.eraseDups.length
  | .strSet xs => some xs.eraseDups.length
  | .boolSet xs => some xs.eraseDups.length
  | _ => none

def eval (env : Env) : Expr → Option Value
  | .var name => env name
  | .lit value => some value
  | .not operand => do
    let b ← (← eval env operand).asBool
    pure (.bool (!b))
  | .and left right => do
    let a ← (← eval env left).asBool
    if a then
      let b ← (← eval env right).asBool
      pure (.bool b)
    else pure (.bool false)
  | .or left right => do
    let a ← (← eval env left).asBool
    if a then pure (.bool true)
    else
      let b ← (← eval env right).asBool
      pure (.bool b)
  | .cmp op left right => do
    let l ← eval env left
    let r ← eval env right
    let b ← evalCompare op l r
    pure (.bool b)
  | .contains collection element => do
    let c ← eval env collection
    let e ← eval env element
    let b ← evalContains c e
    pure (.bool b)
  | .size collection => do
    let c ← eval env collection
    let n ← evalSize c
    pure (.int n)

def evalBool (env : Env) (e : Expr) : Option Bool := do
  let v ← eval env e
  v.asBool

/-! ## 評価器そのものの性質 -/

/-! 結合子の評価を `evalBool` だけで書き直す補題。以降の証明は `eval` を展開せずこれらを使う。 -/

theorem evalBool_not (env : Env) (e : Expr) :
    evalBool env (.not e) = (evalBool env e).map (fun b => !b) := by
  unfold evalBool
  cases h : eval env e with
  | none => simp [eval, h]
  | some v => cases v <;> simp [eval, h, Value.asBool]

theorem evalBool_and (env : Env) (l r : Expr) :
    evalBool env (.and l r) = (evalBool env l).bind (fun a => if a then evalBool env r else some false) := by
  unfold evalBool
  cases hl : eval env l with
  | none => simp [eval, hl]
  | some v =>
    cases v with
    | bool a =>
      cases a with
      | false => simp [eval, hl, Value.asBool]
      | true =>
        cases hr : eval env r with
        | none => simp [eval, hl, hr, Value.asBool]
        | some w => cases w <;> simp [eval, hl, hr, Value.asBool]
    | int _ => simp [eval, hl, Value.asBool]
    | str _ => simp [eval, hl, Value.asBool]
    | intSet _ => simp [eval, hl, Value.asBool]
    | strSet _ => simp [eval, hl, Value.asBool]
    | boolSet _ => simp [eval, hl, Value.asBool]

theorem evalBool_or (env : Env) (l r : Expr) :
    evalBool env (.or l r) = (evalBool env l).bind (fun a => if a then some true else evalBool env r) := by
  unfold evalBool
  cases hl : eval env l with
  | none => simp [eval, hl]
  | some v =>
    cases v with
    | bool a =>
      cases a with
      | true => simp [eval, hl, Value.asBool]
      | false =>
        cases hr : eval env r with
        | none => simp [eval, hl, hr, Value.asBool]
        | some w => cases w <;> simp [eval, hl, hr, Value.asBool]
    | int _ => simp [eval, hl, Value.asBool]
    | str _ => simp [eval, hl, Value.asBool]
    | intSet _ => simp [eval, hl, Value.asBool]
    | strSet _ => simp [eval, hl, Value.asBool]
    | boolSet _ => simp [eval, hl, Value.asBool]

theorem evalBool_not_not (env : Env) (e : Expr) :
    evalBool env (.not (.not e)) = evalBool env e := by
  rw [evalBool_not, evalBool_not]
  cases evalBool env e <;> simp

theorem eval_lit (env : Env) (v : Value) : eval env (.lit v) = some v := rfl

/-! ## Missing values are not equality witnesses

The Ruby side raises `EvaluationError` for an unbound name; the Lean side
returns `none`. In particular, a comparison whose receiver is missing does not
silently become `none = none` (which would be a true Bool). These lemmas pin
that distinction down for the translator and for generated obligations.
-/

theorem eval_cmp_missing_var_eq_none (env : Env) (op : CompareOp) (x y : String)
    (hx : env x = none) :
    eval env (.cmp op (.var x) (.var y)) = none := by
  simp [eval, hx]

theorem evalBool_cmp_missing_var_ne_true (env : Env) (op : CompareOp) (x y : String)
    (hx : env x = none) :
    evalBool env (.cmp op (.var x) (.var y)) ≠ some true := by
  rw [evalBool]
  simp [eval_cmp_missing_var_eq_none env op x y hx]

/-- A missing variable is never a successful Boolean evaluation. -/
theorem evalBool_missing_var_ne_true (env : Env) (name : String)
    (h : env name = none) :
    evalBool env (.var name) ≠ some true := by
  simp [evalBool, eval, h]

/-- `evalBool` can return `none` either because `eval` failed or because the value was not a
Bool. This is the formal distinction between a missing/ill-typed result and a normal Bool. -/
theorem evalBool_none_iff (env : Env) (e : Expr) :
    evalBool env e = none ↔
      eval env e = none ∨ ∃ value, eval env e = some value ∧ value.asBool = none := by
  unfold evalBool
  cases eval env e with
  | none => simp
  | some value => cases value <;> simp [Value.asBool]

/-- `none = none` at the `Option` level is not a normal Bool equality: an unbound receiver makes
the comparison missing instead of evaluating to `some true`. -/
theorem missing_eq_missing_no_bool (env : Env) (op : CompareOp) (left right : String)
    (hleft : env left = none) :
    ¬ ∃ b, evalBool env (.cmp op (.var left) (.var right)) = some b := by
  intro ⟨b, hb⟩
  have hnone : eval env (.cmp op (.var left) (.var right)) = none := by
    simp [eval, hleft]
  unfold evalBool at hb
  simp [hnone] at hb

/-! ## 集合の外延的等価性と外延サイズ -/

theorem evalCompare_eq (left right : Value) :
    evalCompare .eq left right = some (left.extEq right) := rfl

theorem evalCompare_ne (left right : Value) :
    evalCompare .ne left right = some (!left.extEq right) := rfl

theorem evalCompare_intSet_eq (xs ys : List Int) :
    evalCompare .eq (.intSet xs) (.intSet ys) = some (listExtEq xs ys) := rfl

theorem evalCompare_intSet_ne (xs ys : List Int) :
    evalCompare .ne (.intSet xs) (.intSet ys) = some (!listExtEq xs ys) := rfl

/-- Normalising a set to its duplicate-free representation does not change equality. -/
theorem evalCompare_eq_normalize (left right : Value) :
    evalCompare .eq left.normalize right.normalize = evalCompare .eq left right := by
  cases left <;> cases right <;>
    simp [Value.normalize, Value.extEq, evalCompare, listExtEq_eraseDups]



/-- Set equality ignores order and duplicates, like Ruby `Set#==`. -/
theorem evalCompare_set_order_duplicates :
    evalCompare .eq (.intSet [1, 2, 1]) (.intSet [2, 1]) = some true := by
  decide

theorem evalCompare_set_order_duplicates_ne :
    evalCompare .ne (.strSet ["a", "b", "a"]) (.strSet ["b", "a"]) = some false := by
  decide

theorem evalCompare_set_disjoint :
    evalCompare .eq (.boolSet [true, false]) (.boolSet [true]) = some false := by
  decide

theorem eraseDups_length_pos_of_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α}
    (h : x ∈ xs) : 0 < xs.eraseDups.length := by
  have hmem : x ∈ xs.eraseDups := List.mem_eraseDups.mpr h
  cases hdups : xs.eraseDups with
  | nil => simp [hdups] at hmem
  | cons _ _ => simp

theorem evalSize_intSet (xs : List Int) :
    evalSize (.intSet xs) = some xs.eraseDups.length := rfl

theorem evalSize_ignores_duplicates :
    evalSize (.intSet [3, 3, 4, 4, 4]) = some 2 := by
  decide

/-- `Option.bind` distributes over a decidable `if`, so the generated semantic proofs can split
on a membership test that appears under a bind. -/
theorem Option.bind_ite {α β : Type} (condition : Prop) [Decidable condition]
    (left right : Option α) (next : α → Option β) :
    ((if condition then left else right) : Option α).bind next =
      if condition then left.bind next else right.bind next := by
  split <;> rfl

/-- A normal set equality is a Bool even when the two list representations differ. -/
theorem evalBool_set_eq_normal_bool (env : Env) (name : String) (xs ys : List Int) (h : env name = some (.intSet xs)) :
    evalBool env (.cmp .eq (.var name) (.lit (.intSet ys))) = some (listExtEq xs ys) := by
  simp [evalBool, eval, h, evalCompare, Value.extEq, Value.asBool]

/-- Short-circuiting `and` does not evaluate the right operand when the left is false. -/
theorem evalBool_and_false_left (env : Env) (right : Expr) :
    evalBool env (.and (.lit (.bool false)) right) = some false := by
  simp [evalBool, eval, Value.asBool]

/-- Short-circuiting `or` does not evaluate the right operand when the left is true. -/
theorem evalBool_or_true_left (env : Env) (right : Expr) :
    evalBool env (.or (.lit (.bool true)) right) = some true := by
  simp [evalBool, eval, Value.asBool]

/-- A short-circuited operand need not be bound. -/
theorem evalBool_and_short_circuit_unbound (env : Env) (name : String) (_h : env name = none) :
    evalBool env (.and (.lit (.bool false)) (.var name)) = some false :=
  evalBool_and_false_left env (.var name)

/-- Without short-circuiting, the same unbound operand makes the conjunction missing. -/
theorem evalBool_and_unbound_right (env : Env) (name : String) (h : env name = none) :
    evalBool env (.and (.lit (.bool true)) (.var name)) = none := by
  simp [evalBool, eval, h, Value.asBool]

/-! ## 命題論理への還元

`atoms` は not / and / or を除いた最小の部分式。`propEval` は、各原子の真偽を `valuation` で与えたときの命題論理の値。 -/

def atoms : Expr → List Expr
  | .not e => atoms e
  | .and l r => atoms l ++ atoms r
  | .or l r => atoms l ++ atoms r
  | e => [e]

def propEval (valuation : Expr → Bool) : Expr → Bool
  | .not e => !propEval valuation e
  | .and l r => propEval valuation l && propEval valuation r
  | .or l r => propEval valuation l || propEval valuation r
  | e => valuation e

/-- すべての原子が真偽値に評価できる環境。 -/
def AtomsOk (env : Env) (e : Expr) : Prop := ∀ a ∈ atoms e, ∃ b, evalBool env a = some b

theorem evalBool_eq_propEval (env : Env) (e : Expr) (h : AtomsOk env e) :
    evalBool env e = some (propEval (fun a => (evalBool env a).getD false) e) := by
  induction e with
  | not operand ih =>
    have hok : AtomsOk env operand := fun a ha => h a (by simpa [atoms] using ha)
    rw [evalBool_not, ih hok]
    simp [propEval]
  | and left right ihl ihr =>
    have hl : AtomsOk env left := fun a ha => h a (by simp [atoms, ha])
    have hr : AtomsOk env right := fun a ha => h a (by simp [atoms, ha])
    rw [evalBool_and, ihl hl, ihr hr]
    simp only [propEval, Option.bind_some]
    generalize propEval (fun a => (evalBool env a).getD false) left = pl
    generalize propEval (fun a => (evalBool env a).getD false) right = pr
    cases pl <;> cases pr <;> rfl
  | or left right ihl ihr =>
    have hl : AtomsOk env left := fun a ha => h a (by simp [atoms, ha])
    have hr : AtomsOk env right := fun a ha => h a (by simp [atoms, ha])
    rw [evalBool_or, ihl hl, ihr hr]
    simp only [propEval, Option.bind_some]
    generalize propEval (fun a => (evalBool env a).getD false) left = pl
    generalize propEval (fun a => (evalBool env a).getD false) right = pr
    cases pl <;> cases pr <;> rfl
  | var name =>
    obtain ⟨b, hb⟩ := h (.var name) (by simp [atoms])
    simp [propEval, hb]
  | lit value =>
    obtain ⟨b, hb⟩ := h (.lit value) (by simp [atoms])
    simp [propEval, hb]
  | cmp op left right _ _ =>
    obtain ⟨b, hb⟩ := h (.cmp op left right) (by simp [atoms])
    simp [propEval, hb]
  | contains collection element _ _ =>
    obtain ⟨b, hb⟩ := h (.contains collection element) (by simp [atoms])
    simp [propEval, hb]
  | size collection _ =>
    obtain ⟨b, hb⟩ := h (.size collection) (by simp [atoms])
    simp [propEval, hb]

/-- 命題論理で等価な 2 式は、どちらの原子も真偽値に評価できる環境のすべてで、評価器の値が一致する。 -/
theorem evalBool_equiv_of_propEval_equiv (left right : Expr)
    (h : ∀ valuation : Expr → Bool, propEval valuation left = propEval valuation right)
    (env : Env) (hl : AtomsOk env left) (hr : AtomsOk env right) :
    evalBool env left = evalBool env right := by
  rw [evalBool_eq_propEval env left hl, evalBool_eq_propEval env right hr, h]

/-- 事実表の 1 行（変数名と値の組）を評価環境にする。同名の変数が複数あれば先頭を使う。 -/
def Env.ofList (bindings : List (String × Value)) : Env :=
  fun name => (bindings.find? (fun binding => binding.1 == name)).map (·.2)

/-! ## 変数の型だけを仮定した等価性の証明に使う戦術

`policy_unfold` は評価器の定義を展開する。`policy_close` は、残った Bool / Int / List の命題を `grind` か場合分け＋`omega` で閉じる。
生成された定理（`tools/lean_policy_expression_semantics.rb`）が使う。 -/

macro "policy_unfold" : tactic =>
  `(tactic| simp only [evalBool, eval, evalCompare, evalContains, evalSize, Value.asBool, Value.asInt,
    Option.bind_some, Option.bind_none, Option.map_some, Option.map_none])

macro "policy_close" : tactic =>
  `(tactic| first | done | grind |
    ((try (simp_all [Option.bind_some, Option.bind_ite, Option.isSome_some, Option.map_some,
        Value.asBool, Value.extEq])) <;>
      (try split) <;>
        (try (simp_all [Option.bind_some, Option.isSome_some, Option.map_some, Value.asBool,
          Value.extEq])) <;>
        first | omega | exact eraseDups_length_pos_of_mem (by assumption)))

end Rails.PolicyExpression
