import Rails.PolicyExpression

/-
# 型付き Policy Expression IR と型健全性

`Rails/PolicyExpression.lean` の値意味論に対する型層。`Ty` は式の型、`VarTypes` は変数の型環境、
`typeOf` は型付け判断（失敗は `none`）、`WellTyped` は Bool を返す式であること、
`EnvCompatible` は評価環境と型環境の整合性を表す。

証明すること:
* `eval_type_sound`: 型環境と整合する環境では、`typeOf` が成功した式は必ず評価に成功し、
  結果の値型が `typeOf` の結果と一致する（進行＋保存）。比較・所属・サイズを含む全構文が対象。
* `evalBool_total_of_wellTyped`: Bool 型の well-typed 式は必ず `some true` / `some false` に評価される。
  `none` は正常な Bool の等価性ではない。
* `wellTyped_never_none`: well-typed な Bool 式は `none` にならない。

集合どうしの `==` / `!=` は Lean の値意味論（`evalCompare`）が未対応なので、`typeOf` も型エラーにする。
証明しないこと: `typeOf` が Ruby/Quint/SMT の型検査器と一致すること。それぞれの変換は
`policy_expression_backends.rb` の有限領域 translation validation で検査する。
-/

namespace Rails.PolicyExpression

/-- Policy Expression の型。集合は要素型を持つ三種類だけを扱う。 -/
inductive Ty where
  | bool
  | int
  | str
  | intSet
  | strSet
  | boolSet
  deriving DecidableEq, Repr

/-- 値の型。集合値は List 表現だが、意味論は外延的集合として扱う。 -/
def Ty.ofValue : Value → Ty
  | .bool _ => .bool
  | .int _ => .int
  | .str _ => .str
  | .intSet _ => .intSet
  | .strSet _ => .strSet
  | .boolSet _ => .boolSet

/-- 集合型の要素型。集合でなければ `none`。 -/
def Ty.element? : Ty → Option Ty
  | .intSet => some .int
  | .strSet => some .str
  | .boolSet => some .bool
  | _ => none

def Ty.isSet : Ty → Bool
  | .intSet | .strSet | .boolSet => true
  | _ => false

theorem Ty.ofValue_bool_iff {value : Value} :
    Ty.ofValue value = .bool ↔ ∃ b, value = .bool b := by
  cases value <;> simp [Ty.ofValue]

theorem Ty.ofValue_int_iff {value : Value} :
    Ty.ofValue value = .int ↔ ∃ n, value = .int n := by
  cases value <;> simp [Ty.ofValue]

theorem Ty.ofValue_str_iff {value : Value} :
    Ty.ofValue value = .str ↔ ∃ s, value = .str s := by
  cases value <;> simp [Ty.ofValue]

theorem Ty.ofValue_intSet_iff {value : Value} :
    Ty.ofValue value = .intSet ↔ ∃ xs, value = .intSet xs := by
  cases value <;> simp [Ty.ofValue]

theorem Ty.ofValue_strSet_iff {value : Value} :
    Ty.ofValue value = .strSet ↔ ∃ xs, value = .strSet xs := by
  cases value <;> simp [Ty.ofValue]

theorem Ty.ofValue_boolSet_iff {value : Value} :
    Ty.ofValue value = .boolSet ↔ ∃ xs, value = .boolSet xs := by
  cases value <;> simp [Ty.ofValue]

/-- 変数名 → 型。未束縛は `none`。 -/
abbrev VarTypes := String → Option Ty

/-- 式の型付け判断。型エラー・未束縛・集合とスカラーの混同はすべて `none`。 -/
def typeOf (types : VarTypes) : Expr → Option Ty
  | .var name => types name
  | .lit value => some (Ty.ofValue value)
  | .not operand =>
    match typeOf types operand with
    | some .bool => some .bool
    | _ => none
  | .and left right =>
    match typeOf types left, typeOf types right with
    | some .bool, some .bool => some .bool
    | _, _ => none
  | .or left right =>
    match typeOf types left, typeOf types right with
    | some .bool, some .bool => some .bool
    | _, _ => none
  | .cmp op left right =>
    match op with
    | .eq | .ne =>
      match typeOf types left, typeOf types right with
      | some leftTy, some rightTy =>
        if leftTy = rightTy then
          -- 集合どうしの等価性は外延的（`Rails.PolicyExpression.listExtEq`）なので Bool 型。
          some .bool
        else none
      | _, _ => none
    | .gt | .ge | .lt | .le =>
      match typeOf types left, typeOf types right with
      | some .int, some .int => some .bool
      | _, _ => none
  | .contains collection element =>
    match typeOf types collection, typeOf types element with
    | some .intSet, some .int => some .bool
    | some .strSet, some .str => some .bool
    | some .boolSet, some .bool => some .bool
    | _, _ => none
  | .size collection =>
    match typeOf types collection with
    | some .intSet | some .strSet | some .boolSet => some .int
    | _ => none

/-- Bool を返す well-typed な式。 -/
def WellTyped (types : VarTypes) (expression : Expr) : Prop :=
  typeOf types expression = some .bool

/-- 評価環境と型環境の整合性。型のある変数は必ず値を持ち、環境の値の型は型環境と一致する。 -/
def EnvCompatible (env : Env) (types : VarTypes) : Prop :=
  (∀ name ty, types name = some ty → ∃ value, env name = some value ∧ Ty.ofValue value = ty) ∧
  (∀ name value, env name = some value → types name = some (Ty.ofValue value))

/-- 進行＋保存: 型環境と整合する環境では、`typeOf` が成功した式は必ず評価に成功し、
結果の値型が `typeOf` の結果と一致する。 -/
theorem eval_type_sound (env : Env) (types : VarTypes) (hcompat : EnvCompatible env types) :
    ∀ (expression : Expr) (ty : Ty), typeOf types expression = some ty →
      ∃ value, eval env expression = some value ∧ Ty.ofValue value = ty := by
  intro expression
  induction expression with
  | var name =>
    intro ty h
    simp only [typeOf] at h
    obtain ⟨value, hvalue, hty⟩ := hcompat.1 name ty h
    exact ⟨value, by simp [eval, hvalue], hty⟩
  | lit value =>
    intro ty h
    simp only [typeOf, Option.some.injEq] at h
    exact ⟨value, rfl, h⟩
  | not operand ih =>
    intro ty h
    cases hoperand : typeOf types operand with
    | none => simp [typeOf, hoperand] at h
    | some operandTy =>
      cases operandTy with
      | bool =>
        simp only [typeOf, hoperand, Option.some.injEq] at h
        subst ty
        obtain ⟨value, hvalue, hty⟩ := ih .bool hoperand
        rcases (Ty.ofValue_bool_iff.mp hty) with ⟨b, rfl⟩
        exact ⟨.bool (!b), by simp [eval, hvalue, Value.asBool, Option.bind_some], rfl⟩
      | int => simp [typeOf, hoperand] at h
      | str => simp [typeOf, hoperand] at h
      | intSet => simp [typeOf, hoperand] at h
      | strSet => simp [typeOf, hoperand] at h
      | boolSet => simp [typeOf, hoperand] at h
  | and left right ihl ihr =>
    intro ty h
    cases hl : typeOf types left with
    | none => simp [typeOf, hl] at h
    | some leftTy =>
      cases hr : typeOf types right with
      | none => simp [typeOf, hl, hr] at h
      | some rightTy =>
        cases leftTy <;> cases rightTy <;> simp [typeOf, hl, hr] at h
        subst ty
        obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .bool hl
        obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .bool hr
        rcases (Ty.ofValue_bool_iff.mp hleftTy) with ⟨leftBool, rfl⟩
        rcases (Ty.ofValue_bool_iff.mp hrightTy) with ⟨rightBool, rfl⟩
        cases leftBool <;> simp [eval, hleftValue, hrightValue, Value.asBool, Option.bind_some, Ty.ofValue]
  | or left right ihl ihr =>
    intro ty h
    cases hl : typeOf types left with
    | none => simp [typeOf, hl] at h
    | some leftTy =>
      cases hr : typeOf types right with
      | none => simp [typeOf, hl, hr] at h
      | some rightTy =>
        cases leftTy <;> cases rightTy <;> simp [typeOf, hl, hr] at h
        subst ty
        obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .bool hl
        obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .bool hr
        rcases (Ty.ofValue_bool_iff.mp hleftTy) with ⟨leftBool, rfl⟩
        rcases (Ty.ofValue_bool_iff.mp hrightTy) with ⟨rightBool, rfl⟩
        cases leftBool <;> simp [eval, hleftValue, hrightValue, Value.asBool, Option.bind_some, Ty.ofValue]
  | cmp op left right ihl ihr =>
    intro ty h
    cases hl : typeOf types left with
    | none => cases op <;> simp [typeOf, hl] at h
    | some leftTy =>
      cases hr : typeOf types right with
      | none => cases op <;> simp [typeOf, hl, hr] at h
      | some rightTy =>
        cases op with
        | eq =>
          cases leftTy with
          | bool =>
            cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
            subst ty
            obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .bool hl
            obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .bool hr
            rcases (Ty.ofValue_bool_iff.mp hleftTy) with ⟨a, rfl⟩
            rcases (Ty.ofValue_bool_iff.mp hrightTy) with ⟨b, rfl⟩
            exact ⟨.bool (decide (a = b)), by simp [eval, hleftValue, hrightValue, evalCompare, Value.extEq], rfl⟩
          | int =>
            cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
            subst ty
            obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .int hl
            obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .int hr
            rcases (Ty.ofValue_int_iff.mp hleftTy) with ⟨a, rfl⟩
            rcases (Ty.ofValue_int_iff.mp hrightTy) with ⟨b, rfl⟩
            exact ⟨.bool (decide (a = b)), by simp [eval, hleftValue, hrightValue, evalCompare, Value.extEq], rfl⟩
          | str =>
            cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
            subst ty
            obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .str hl
            obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .str hr
            rcases (Ty.ofValue_str_iff.mp hleftTy) with ⟨a, rfl⟩
            rcases (Ty.ofValue_str_iff.mp hrightTy) with ⟨b, rfl⟩
            exact ⟨.bool (decide (a = b)), by simp [eval, hleftValue, hrightValue, evalCompare, Value.extEq], rfl⟩
          | intSet =>
            cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
            subst ty
            obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .intSet hl
            obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .intSet hr
            rcases (Ty.ofValue_intSet_iff.mp hleftTy) with ⟨xs, rfl⟩
            rcases (Ty.ofValue_intSet_iff.mp hrightTy) with ⟨ys, rfl⟩
            exact ⟨.bool (listExtEq xs ys), by simp [eval, hleftValue, hrightValue, evalCompare, Value.extEq], rfl⟩
          | strSet =>
            cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
            subst ty
            obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .strSet hl
            obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .strSet hr
            rcases (Ty.ofValue_strSet_iff.mp hleftTy) with ⟨xs, rfl⟩
            rcases (Ty.ofValue_strSet_iff.mp hrightTy) with ⟨ys, rfl⟩
            exact ⟨.bool (listExtEq xs ys), by simp [eval, hleftValue, hrightValue, evalCompare, Value.extEq], rfl⟩
          | boolSet =>
            cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
            subst ty
            obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .boolSet hl
            obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .boolSet hr
            rcases (Ty.ofValue_boolSet_iff.mp hleftTy) with ⟨xs, rfl⟩
            rcases (Ty.ofValue_boolSet_iff.mp hrightTy) with ⟨ys, rfl⟩
            exact ⟨.bool (listExtEq xs ys), by simp [eval, hleftValue, hrightValue, evalCompare, Value.extEq], rfl⟩
        | ne =>
          cases leftTy with
          | bool =>
            cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
            subst ty
            obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .bool hl
            obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .bool hr
            rcases (Ty.ofValue_bool_iff.mp hleftTy) with ⟨a, rfl⟩
            rcases (Ty.ofValue_bool_iff.mp hrightTy) with ⟨b, rfl⟩
            exact ⟨.bool (decide (a ≠ b)), by simp [eval, hleftValue, hrightValue, evalCompare, Value.extEq], rfl⟩
          | int =>
            cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
            subst ty
            obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .int hl
            obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .int hr
            rcases (Ty.ofValue_int_iff.mp hleftTy) with ⟨a, rfl⟩
            rcases (Ty.ofValue_int_iff.mp hrightTy) with ⟨b, rfl⟩
            exact ⟨.bool (decide (a ≠ b)), by simp [eval, hleftValue, hrightValue, evalCompare, Value.extEq], rfl⟩
          | str =>
            cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
            subst ty
            obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .str hl
            obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .str hr
            rcases (Ty.ofValue_str_iff.mp hleftTy) with ⟨a, rfl⟩
            rcases (Ty.ofValue_str_iff.mp hrightTy) with ⟨b, rfl⟩
            exact ⟨.bool (decide (a ≠ b)), by simp [eval, hleftValue, hrightValue, evalCompare, Value.extEq], rfl⟩
          | intSet =>
            cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
            subst ty
            obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .intSet hl
            obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .intSet hr
            rcases (Ty.ofValue_intSet_iff.mp hleftTy) with ⟨xs, rfl⟩
            rcases (Ty.ofValue_intSet_iff.mp hrightTy) with ⟨ys, rfl⟩
            exact ⟨.bool (!listExtEq xs ys), by simp [eval, hleftValue, hrightValue, evalCompare, Value.extEq], rfl⟩
          | strSet =>
            cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
            subst ty
            obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .strSet hl
            obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .strSet hr
            rcases (Ty.ofValue_strSet_iff.mp hleftTy) with ⟨xs, rfl⟩
            rcases (Ty.ofValue_strSet_iff.mp hrightTy) with ⟨ys, rfl⟩
            exact ⟨.bool (!listExtEq xs ys), by simp [eval, hleftValue, hrightValue, evalCompare, Value.extEq], rfl⟩
          | boolSet =>
            cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
            subst ty
            obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .boolSet hl
            obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .boolSet hr
            rcases (Ty.ofValue_boolSet_iff.mp hleftTy) with ⟨xs, rfl⟩
            rcases (Ty.ofValue_boolSet_iff.mp hrightTy) with ⟨ys, rfl⟩
            exact ⟨.bool (!listExtEq xs ys), by simp [eval, hleftValue, hrightValue, evalCompare, Value.extEq], rfl⟩
        | gt =>
          cases leftTy <;> cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
          subst ty
          obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .int hl
          obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .int hr
          rcases (Ty.ofValue_int_iff.mp hleftTy) with ⟨a, rfl⟩
          rcases (Ty.ofValue_int_iff.mp hrightTy) with ⟨b, rfl⟩
          exact ⟨.bool (decide (a > b)), by simp [eval, hleftValue, hrightValue, evalCompare, Value.asInt, Option.bind_some], rfl⟩
        | ge =>
          cases leftTy <;> cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
          subst ty
          obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .int hl
          obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .int hr
          rcases (Ty.ofValue_int_iff.mp hleftTy) with ⟨a, rfl⟩
          rcases (Ty.ofValue_int_iff.mp hrightTy) with ⟨b, rfl⟩
          exact ⟨.bool (decide (a ≥ b)), by simp [eval, hleftValue, hrightValue, evalCompare, Value.asInt, Option.bind_some], rfl⟩
        | lt =>
          cases leftTy <;> cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
          subst ty
          obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .int hl
          obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .int hr
          rcases (Ty.ofValue_int_iff.mp hleftTy) with ⟨a, rfl⟩
          rcases (Ty.ofValue_int_iff.mp hrightTy) with ⟨b, rfl⟩
          exact ⟨.bool (decide (a < b)), by simp [eval, hleftValue, hrightValue, evalCompare, Value.asInt, Option.bind_some], rfl⟩
        | le =>
          cases leftTy <;> cases rightTy <;> simp [typeOf, hl, hr, Option.some.injEq] at h
          subst ty
          obtain ⟨leftValue, hleftValue, hleftTy⟩ := ihl .int hl
          obtain ⟨rightValue, hrightValue, hrightTy⟩ := ihr .int hr
          rcases (Ty.ofValue_int_iff.mp hleftTy) with ⟨a, rfl⟩
          rcases (Ty.ofValue_int_iff.mp hrightTy) with ⟨b, rfl⟩
          exact ⟨.bool (decide (a ≤ b)), by simp [eval, hleftValue, hrightValue, evalCompare, Value.asInt, Option.bind_some], rfl⟩
  | contains collection element ihc ihe =>
    intro ty h
    cases hc : typeOf types collection with
    | none => simp [typeOf, hc] at h
    | some collectionTy =>
      cases he : typeOf types element with
      | none => simp [typeOf, hc, he] at h
      | some elementTy =>
        cases collectionTy with
        | bool => cases elementTy <;> simp [typeOf, hc, he] at h
        | int => cases elementTy <;> simp [typeOf, hc, he] at h
        | str => cases elementTy <;> simp [typeOf, hc, he] at h
        | intSet =>
          cases elementTy <;> simp [typeOf, hc, he, Option.some.injEq] at h
          subst ty
          obtain ⟨collectionValue, hcollectionValue, hcollectionTy⟩ := ihc .intSet hc
          obtain ⟨elementValue, helementValue, helementTy⟩ := ihe .int he
          rcases (Ty.ofValue_intSet_iff.mp hcollectionTy) with ⟨xs, rfl⟩
          rcases (Ty.ofValue_int_iff.mp helementTy) with ⟨n, rfl⟩
          exact ⟨.bool (decide (n ∈ xs)), by simp [eval, hcollectionValue, helementValue, evalContains], rfl⟩
        | strSet =>
          cases elementTy <;> simp [typeOf, hc, he, Option.some.injEq] at h
          subst ty
          obtain ⟨collectionValue, hcollectionValue, hcollectionTy⟩ := ihc .strSet hc
          obtain ⟨elementValue, helementValue, helementTy⟩ := ihe .str he
          rcases (Ty.ofValue_strSet_iff.mp hcollectionTy) with ⟨xs, rfl⟩
          rcases (Ty.ofValue_str_iff.mp helementTy) with ⟨s, rfl⟩
          exact ⟨.bool (decide (s ∈ xs)), by simp [eval, hcollectionValue, helementValue, evalContains], rfl⟩
        | boolSet =>
          cases elementTy <;> simp [typeOf, hc, he, Option.some.injEq] at h
          subst ty
          obtain ⟨collectionValue, hcollectionValue, hcollectionTy⟩ := ihc .boolSet hc
          obtain ⟨elementValue, helementValue, helementTy⟩ := ihe .bool he
          rcases (Ty.ofValue_boolSet_iff.mp hcollectionTy) with ⟨xs, rfl⟩
          rcases (Ty.ofValue_bool_iff.mp helementTy) with ⟨b, rfl⟩
          exact ⟨.bool (decide (b ∈ xs)), by simp [eval, hcollectionValue, helementValue, evalContains], rfl⟩
  | size collection ih =>
    intro ty h
    cases hc : typeOf types collection with
    | none => simp [typeOf, hc] at h
    | some collectionTy =>
      cases collectionTy with
      | bool => simp [typeOf, hc] at h
      | int => simp [typeOf, hc] at h
      | str => simp [typeOf, hc] at h
      | intSet =>
        simp only [typeOf, hc, Option.some.injEq] at h
        subst ty
        obtain ⟨collectionValue, hcollectionValue, hcollectionTy⟩ := ih .intSet hc
        rcases (Ty.ofValue_intSet_iff.mp hcollectionTy) with ⟨xs, rfl⟩
        exact ⟨.int xs.eraseDups.length, by simp [eval, hcollectionValue, evalSize], rfl⟩
      | strSet =>
        simp only [typeOf, hc, Option.some.injEq] at h
        subst ty
        obtain ⟨collectionValue, hcollectionValue, hcollectionTy⟩ := ih .strSet hc
        rcases (Ty.ofValue_strSet_iff.mp hcollectionTy) with ⟨xs, rfl⟩
        exact ⟨.int xs.eraseDups.length, by simp [eval, hcollectionValue, evalSize], rfl⟩
      | boolSet =>
        simp only [typeOf, hc, Option.some.injEq] at h
        subst ty
        obtain ⟨collectionValue, hcollectionValue, hcollectionTy⟩ := ih .boolSet hc
        rcases (Ty.ofValue_boolSet_iff.mp hcollectionTy) with ⟨xs, rfl⟩
        exact ⟨.int xs.eraseDups.length, by simp [eval, hcollectionValue, evalSize], rfl⟩

/-- A well-typed Bool expression evaluates to a normal Bool. -/
theorem evalBool_total_of_wellTyped (env : Env) (types : VarTypes) (hcompat : EnvCompatible env types)
    (expression : Expr) (hwell : WellTyped types expression) :
    ∃ b, evalBool env expression = some b := by
  obtain ⟨value, hvalue, hty⟩ :=
    eval_type_sound env types hcompat expression .bool hwell
  rcases (Ty.ofValue_bool_iff.mp hty) with ⟨b, rfl⟩
  exact ⟨b, by simp [evalBool, hvalue, Value.asBool]⟩

/-- Normal Bool equality is distinct from an unbound/typed-error `none`. -/
theorem wellTyped_never_none (env : Env) (types : VarTypes) (hcompat : EnvCompatible env types)
    (expression : Expr) (hwell : WellTyped types expression) :
    evalBool env expression ≠ none := by
  obtain ⟨b, hb⟩ := evalBool_total_of_wellTyped env types hcompat expression hwell
  simp [hb]

/-- A type-carrying expression: syntax, inferred type, and the typing derivation. -/
structure TypedExpr (types : VarTypes) where
  expr : Expr
  ty : Ty
  typing : typeOf types expr = some ty

/-- A typed expression whose type is Bool, i.e. an executable policy predicate. -/
abbrev WellTypedExpr (types : VarTypes) := { expression : TypedExpr types // expression.ty = .bool }

/-- Progress and preservation for the type-carrying AST. -/
theorem TypedExpr.eval_sound (env : Env) (types : VarTypes) (hcompat : EnvCompatible env types)
    (expression : TypedExpr types) :
    ∃ value, eval env expression.expr = some value ∧ Ty.ofValue value = expression.ty :=
  eval_type_sound env types hcompat expression.expr expression.ty expression.typing

/-- Every atom of a well-typed Bool expression evaluates to a normal Bool. This connects the
type layer to `AtomsOk`, hence to `evalBool_eq_propEval` and the propositional equivalence proof. -/
theorem wellTyped_atomsOk (env : Env) (types : VarTypes) (hcompat : EnvCompatible env types)
    (expression : Expr) (hwell : WellTyped types expression) :
    AtomsOk env expression := by
  induction expression with
  | not operand ih =>
    have hoperand : WellTyped types operand := by
      unfold WellTyped at hwell ⊢
      cases ht : typeOf types operand with
      | none => simp [typeOf, ht] at hwell
      | some operandTy => cases operandTy <;> simp [typeOf, ht] at hwell ⊢
    simpa [AtomsOk, atoms] using ih hoperand
  | and left right ihl ihr =>
    have hl : WellTyped types left := by
      unfold WellTyped at hwell ⊢
      cases hlty : typeOf types left with
      | none => simp [typeOf, hlty] at hwell
      | some leftTy =>
        cases hrty : typeOf types right with
        | none => simp [typeOf, hlty, hrty] at hwell
        | some rightTy => cases leftTy <;> cases rightTy <;> simp [typeOf, hlty, hrty] at hwell ⊢
    have hr : WellTyped types right := by
      unfold WellTyped at hwell ⊢
      cases hlty : typeOf types left with
      | none => simp [typeOf, hlty] at hwell
      | some leftTy =>
        cases hrty : typeOf types right with
        | none => simp [typeOf, hlty, hrty] at hwell
        | some rightTy => cases leftTy <;> cases rightTy <;> simp [typeOf, hlty, hrty] at hwell ⊢
    unfold AtomsOk
    intro atom hmem
    simp only [atoms, List.mem_append] at hmem
    exact hmem.elim (ihl hl atom) (ihr hr atom)
  | or left right ihl ihr =>
    have hl : WellTyped types left := by
      unfold WellTyped at hwell ⊢
      cases hlty : typeOf types left with
      | none => simp [typeOf, hlty] at hwell
      | some leftTy =>
        cases hrty : typeOf types right with
        | none => simp [typeOf, hlty, hrty] at hwell
        | some rightTy => cases leftTy <;> cases rightTy <;> simp [typeOf, hlty, hrty] at hwell ⊢
    have hr : WellTyped types right := by
      unfold WellTyped at hwell ⊢
      cases hlty : typeOf types left with
      | none => simp [typeOf, hlty] at hwell
      | some leftTy =>
        cases hrty : typeOf types right with
        | none => simp [typeOf, hlty, hrty] at hwell
        | some rightTy => cases leftTy <;> cases rightTy <;> simp [typeOf, hlty, hrty] at hwell ⊢
    unfold AtomsOk
    intro atom hmem
    simp only [atoms, List.mem_append] at hmem
    exact hmem.elim (ihl hl atom) (ihr hr atom)
  | var name =>
    unfold AtomsOk
    intro atom hmem
    have hmem' : atom = .var name := by simpa [atoms] using hmem
    subst hmem'
    exact evalBool_total_of_wellTyped env types hcompat _ hwell
  | lit value =>
    unfold AtomsOk
    intro atom hmem
    have hmem' : atom = .lit value := by simpa [atoms] using hmem
    subst hmem'
    exact evalBool_total_of_wellTyped env types hcompat _ hwell
  | cmp op left right _ _ =>
    unfold AtomsOk
    intro atom hmem
    have hmem' : atom = .cmp op left right := by simpa [atoms] using hmem
    subst hmem'
    exact evalBool_total_of_wellTyped env types hcompat _ hwell
  | contains collection element _ _ =>
    unfold AtomsOk
    intro atom hmem
    have hmem' : atom = .contains collection element := by simpa [atoms] using hmem
    subst hmem'
    exact evalBool_total_of_wellTyped env types hcompat _ hwell
  | size collection _ =>
    unfold AtomsOk
    intro atom hmem
    have hmem' : atom = .size collection := by simpa [atoms] using hmem
    subst hmem'
    exact evalBool_total_of_wellTyped env types hcompat _ hwell

/-- Well-typed Bool expressions evaluate to the propositional value of their atoms. -/
theorem evalBool_eq_propEval_of_wellTyped (env : Env) (types : VarTypes) (hcompat : EnvCompatible env types)
    (expression : Expr) (hwell : WellTyped types expression) :
    evalBool env expression = some (propEval (fun a => (evalBool env a).getD false) expression) :=
  evalBool_eq_propEval env expression (wellTyped_atomsOk env types hcompat expression hwell)

/-- A failed type check is `none`. -/
example : typeOf (fun _ => none) (.var "x") = none := rfl

/-- Comparing different types is a type error. -/
example : typeOf (fun name => if name = "x" then some .int else some .str)
    (.cmp .eq (.var "x") (.var "y")) = none := by
  simp [typeOf]

/-- Set equality is extensional and therefore Bool-typed when both sides have the same set type. -/
example : typeOf (fun _ => some .intSet) (.cmp .eq (.var "x") (.var "y")) = some .bool := by
  simp [typeOf]

/-- Mixing a set and a scalar in `contains` is a type error. -/
example : typeOf (fun name => if name = "x" then some .intSet else some .int)
    (.contains (.var "x") (.var "x")) = none := by
  simp [typeOf]

/-- Short-circuiting `and` is well typed when both sides are Bool. -/
example : WellTyped (fun _ => some .bool) (.and (.var "a") (.var "b")) := rfl

/-- `contains` is Bool-typed when the element type matches the set element type. -/
example : typeOf (fun name => if name = "xs" then some .intSet else some .int)
    (.contains (.var "xs") (.var "n")) = some .bool := by
  simp [typeOf]

end Rails.PolicyExpression
