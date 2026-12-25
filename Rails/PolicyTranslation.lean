import Rails.PolicyExpressionTyping

set_option linter.unusedSimpArgs false

/-!
# Policy IR translation to a target AST

`Rails/PolicyExpression.lean` defines the canonical Boolean policy IR. The
Ruby, Quint, JSON, and SMT-LIB serializers in
`lib/rails_formal/policy_expression_backends.rb` are validated by finite-row
translation validation, but that does not by itself define the target language.

This file defines a small target AST, a translation from the canonical IR, a
readback, and an independent target evaluator. It proves, separately:

* `untranslate_translate`: the target AST readback is structure-preserving;
* `translate_type_preserved`: translation preserves the canonical static type;
* `translate_eval_preserved`: under a variable-type-compatible environment,
  the target evaluator returns the translated canonical value.

The generated Ruby/Quint/JSON artifacts are still linked to this target AST by
the readback checks in `policy_expression_backends.rb`. The SMT serializer only
supports the scalar fragment (`no set constructor`); that restriction is
recorded by `TargetExpr.isScalar` and in the Ruby scope matrix. This is
translation validation, not a proof that a serializer implementation, MRI,
Quint's runtime, or Z3's theory implementation is correct.
-/

namespace Rails.PolicyExpression

/-- A target expression shape shared by the emitted Ruby/Quint/JSON subset. Set
literals are atomic values because the serializers print them as literals. -/
inductive TargetExpr where
  | var (name : String)
  | litInt (value : Int)
  | litStr (value : String)
  | litBool (value : Bool)
  | litSetInt (values : List Int)
  | litSetStr (values : List String)
  | litSetBool (values : List Bool)
  | not (operand : TargetExpr)
  | and (left right : TargetExpr)
  | or (left right : TargetExpr)
  | cmp (op : CompareOp) (left right : TargetExpr)
  | contains (collection element : TargetExpr)
  | size (collection : TargetExpr)
  deriving DecidableEq, Repr, Inhabited

/-- A target value. This is deliberately a separate inductive type from
`Value`; the two embeddings below make the relation explicit. -/
inductive TargetValue where
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | intSet (xs : List Int)
  | strSet (xs : List String)
  | boolSet (xs : List Bool)
  deriving DecidableEq, Repr

def TargetValue.ofValue : Value → TargetValue
  | .bool b => .bool b
  | .int n => .int n
  | .str s => .str s
  | .intSet xs => .intSet xs
  | .strSet xs => .strSet xs
  | .boolSet xs => .boolSet xs

def TargetValue.toValue : TargetValue → Value
  | .bool b => .bool b
  | .int n => .int n
  | .str s => .str s
  | .intSet xs => .intSet xs
  | .strSet xs => .strSet xs
  | .boolSet xs => .boolSet xs

/-- Alias used by external readers and by the generated-artifact binding. -/
abbrev Value.toTargetValue : Value → TargetValue := TargetValue.ofValue

@[simp] theorem TargetValue.toValue_ofValue (value : Value) :
    (TargetValue.ofValue value).toValue = value := by
  cases value <;> rfl

/-- Translation from the canonical IR into the target AST. -/
def translate : Expr → TargetExpr
  | .var name => .var name
  | .lit (.bool b) => .litBool b
  | .lit (.int n) => .litInt n
  | .lit (.str s) => .litStr s
  | .lit (.intSet xs) => .litSetInt xs
  | .lit (.strSet xs) => .litSetStr xs
  | .lit (.boolSet xs) => .litSetBool xs
  | .not operand => .not (translate operand)
  | .and left right => .and (translate left) (translate right)
  | .or left right => .or (translate left) (translate right)
  | .cmp op left right => .cmp op (translate left) (translate right)
  | .contains collection element => .contains (translate collection) (translate element)
  | .size collection => .size (translate collection)

/-- Structural readback from the target AST. This is the function the artifact
readback checks must implement; the Ruby implementation is independently
checked against generated text. -/
def untranslate : TargetExpr → Expr
  | .var name => .var name
  | .litInt n => .lit (.int n)
  | .litStr s => .lit (.str s)
  | .litBool b => .lit (.bool b)
  | .litSetInt xs => .lit (.intSet xs)
  | .litSetStr xs => .lit (.strSet xs)
  | .litSetBool xs => .lit (.boolSet xs)
  | .not operand => .not (untranslate operand)
  | .and left right => .and (untranslate left) (untranslate right)
  | .or left right => .or (untranslate left) (untranslate right)
  | .cmp op left right => .cmp op (untranslate left) (untranslate right)
  | .contains collection element => .contains (untranslate collection) (untranslate element)
  | .size collection => .size (untranslate collection)

theorem untranslate_translate (expression : Expr) :
    untranslate (translate expression) = expression := by
  induction expression with
  | var name => rfl
  | lit value => cases value <;> rfl
  | not operand ih => simp [translate, untranslate, ih]
  | and left right ihl ihr => simp [translate, untranslate, ihl, ihr]
  | or left right ihl ihr => simp [translate, untranslate, ihl, ihr]
  | cmp op left right ihl ihr => simp [translate, untranslate, ihl, ihr]
  | contains collection element ihl ihr => simp [translate, untranslate, ihl, ihr]
  | size collection ih => simp [translate, untranslate, ih]

/-- Type of a target expression. -/
def targetTypeOf (types : VarTypes) : TargetExpr → Option Ty
  | .var name => types name
  | .litInt _ => some .int
  | .litStr _ => some .str
  | .litBool _ => some .bool
  | .litSetInt _ => some .intSet
  | .litSetStr _ => some .strSet
  | .litSetBool _ => some .boolSet
  | .not operand =>
    match targetTypeOf types operand with
    | some .bool => some .bool
    | _ => none
  | .and left right =>
    match targetTypeOf types left, targetTypeOf types right with
    | some .bool, some .bool => some .bool
    | _, _ => none
  | .or left right =>
    match targetTypeOf types left, targetTypeOf types right with
    | some .bool, some .bool => some .bool
    | _, _ => none
  | .cmp op left right =>
    match op with
    | .eq | .ne =>
      match targetTypeOf types left, targetTypeOf types right with
      | some leftTy, some rightTy => if leftTy = rightTy then some .bool else none
      | _, _ => none
    | .gt | .ge | .lt | .le =>
      match targetTypeOf types left, targetTypeOf types right with
      | some .int, some .int => some .bool
      | _, _ => none
  | .contains collection element =>
    match targetTypeOf types collection, targetTypeOf types element with
    | some .intSet, some .int => some .bool
    | some .strSet, some .str => some .bool
    | some .boolSet, some .bool => some .bool
    | _, _ => none
  | .size collection =>
    match targetTypeOf types collection with
    | some .intSet | some .strSet | some .boolSet => some .int
    | _ => none

/-- Translation preserves the canonical typing judgement exactly. -/
theorem translate_type_preserved (types : VarTypes) (expression : Expr) :
    targetTypeOf types (translate expression) = typeOf types expression := by
  induction expression with
  | var name => rfl
  | lit value => cases value <;> rfl
  | not operand ih =>
    simp only [translate, targetTypeOf, typeOf]
    rw [ih]
    rfl
  | and left right ihl ihr =>
    simp only [translate, targetTypeOf, typeOf]
    rw [ihl, ihr]
    rfl
  | or left right ihl ihr =>
    simp only [translate, targetTypeOf, typeOf]
    rw [ihl, ihr]
    rfl
  | cmp op left right ihl ihr =>
    simp only [translate, targetTypeOf, typeOf]
    rw [ihl, ihr]
    rfl
  | contains collection element ihl ihr =>
    simp only [translate, targetTypeOf, typeOf]
    rw [ihl, ihr]
    rfl
  | size collection ih =>
    simp only [translate, targetTypeOf, typeOf]
    rw [ih]
    rfl
def TargetValue.asBool : TargetValue → Option Bool
  | .bool b => some b
  | _ => none

def TargetValue.asInt : TargetValue → Option Int
  | .int n => some n
  | _ => none

def TargetValue.extEq (left right : TargetValue) : Bool :=
  left.toValue.extEq right.toValue

def targetCompare (op : CompareOp) (left right : TargetValue) : Option Bool :=
  match op with
  | .eq => some (left.extEq right)
  | .ne => some (!left.extEq right)
  | .gt => do let a ← left.asInt; let b ← right.asInt; pure (decide (a > b))
  | .ge => do let a ← left.asInt; let b ← right.asInt; pure (decide (a ≥ b))
  | .lt => do let a ← left.asInt; let b ← right.asInt; pure (decide (a < b))
  | .le => do let a ← left.asInt; let b ← right.asInt; pure (decide (a ≤ b))

def targetContains : TargetValue → TargetValue → Option Bool
  | .intSet xs, .int n => some (decide (n ∈ xs))
  | .strSet xs, .str s => some (decide (s ∈ xs))
  | .boolSet xs, .bool b => some (decide (b ∈ xs))
  | _, _ => none

def targetSize : TargetValue → Option Int
  | .intSet xs => some xs.eraseDups.length
  | .strSet xs => some xs.eraseDups.length
  | .boolSet xs => some xs.eraseDups.length
  | _ => none

def targetEval (env : String → Option TargetValue) : TargetExpr → Option TargetValue
  | .var name => env name
  | .litInt n => some (.int n)
  | .litStr s => some (.str s)
  | .litBool b => some (.bool b)
  | .litSetInt xs => some (.intSet xs)
  | .litSetStr xs => some (.strSet xs)
  | .litSetBool xs => some (.boolSet xs)
  | .not operand => do
    let b ← (← targetEval env operand).asBool
    pure (.bool (!b))
  | .and left right => do
    let a ← (← targetEval env left).asBool
    if a then
      let b ← (← targetEval env right).asBool
      pure (.bool b)
    else pure (.bool false)
  | .or left right => do
    let a ← (← targetEval env left).asBool
    if a then pure (.bool true)
    else
      let b ← (← targetEval env right).asBool
      pure (.bool b)
  | .cmp op left right => do
    let l ← targetEval env left
    let r ← targetEval env right
    let b ← targetCompare op l r
    pure (.bool b)
  | .contains collection element => do
    let c ← targetEval env collection
    let e ← targetEval env element
    let b ← targetContains c e
    pure (.bool b)
  | .size collection => do
    let c ← targetEval env collection
    let n ← targetSize c
    pure (.int n)

def targetEnvOf (env : Env) : String → Option TargetValue :=
  fun name => (env name).map TargetValue.ofValue

@[simp] theorem targetValue_asBool_ofValue (value : Value) :
    (TargetValue.ofValue value).asBool = value.asBool := by
  cases value <;> rfl

@[simp] theorem targetValue_asInt_ofValue (value : Value) :
    (TargetValue.ofValue value).asInt = value.asInt := by
  cases value <;> rfl

theorem targetValue_extEq_ofValue (left right : Value) :
    (TargetValue.ofValue left).extEq (TargetValue.ofValue right) = left.extEq right := by
  cases left <;> cases right <;>
    unfold TargetValue.extEq TargetValue.toValue TargetValue.ofValue Value.extEq <;> rfl

theorem targetCompare_ofValue (op : CompareOp) (left right : Value) :
    targetCompare op (TargetValue.ofValue left) (TargetValue.ofValue right) = evalCompare op left right := by
  cases op <;> cases left <;> cases right <;>
    unfold targetCompare evalCompare TargetValue.ofValue TargetValue.asInt Value.asInt
      TargetValue.extEq TargetValue.toValue Value.extEq <;> rfl

theorem targetContains_ofValue (collection element : Value) :
    targetContains (TargetValue.ofValue collection) (TargetValue.ofValue element) =
      evalContains collection element := by
  cases collection <;> cases element <;>
    unfold targetContains evalContains TargetValue.ofValue <;> rfl

theorem targetSize_ofValue (collection : Value) :
    targetSize (TargetValue.ofValue collection) = evalSize collection := by
  cases collection <;> unfold targetSize evalSize TargetValue.ofValue <;> rfl

/-- Evaluation preservation. The target evaluator is an independent definition;
this theorem relates it to the canonical evaluator under the explicit value
embedding. -/
theorem translate_eval_preserved (env : Env) (expression : Expr) :
    targetEval (targetEnvOf env) (translate expression) =
      (eval env expression).map TargetValue.ofValue := by
  induction expression with
  | var name => simp [translate, targetEval, targetEnvOf, eval]
  | lit value => cases value <;> unfold TargetValue.ofValue <;> simp [translate, targetEval, eval]
  | not operand ih =>
    cases h : eval env operand with
    | none => simp [translate, targetEval, eval, h, ih]
    | some value =>
      cases value <;>
        simp [translate, targetEval, eval, h, ih, Value.asBool, TargetValue.ofValue, TargetValue.asBool,
          Option.bind_some]
  | and left right ihl ihr =>
    cases hl : eval env left with
    | none => simp [translate, targetEval, eval, hl, ihl, ihr]
    | some leftValue =>
      cases leftValue <;>
        simp [translate, targetEval, eval, hl, ihl, ihr, Value.asBool, TargetValue.ofValue, TargetValue.asBool]
      case bool b =>
        cases b
        · simp [translate, targetEval, eval, hl, ihl, ihr, Value.asBool, TargetValue.ofValue, TargetValue.asBool]
        · cases hr : eval env right with
          | none => simp [translate, targetEval, eval, hl, hr, ihl, ihr, Value.asBool, TargetValue.ofValue,
              TargetValue.asBool]
          | some rightValue =>
            cases rightValue <;>
              simp [translate, targetEval, eval, hl, hr, ihl, ihr, Value.asBool, TargetValue.ofValue,
                TargetValue.asBool, Option.bind_some]
  | or left right ihl ihr =>
    cases hl : eval env left with
    | none => simp [translate, targetEval, eval, hl, ihl, ihr]
    | some leftValue =>
      cases leftValue <;>
        simp [translate, targetEval, eval, hl, ihl, ihr, Value.asBool, TargetValue.ofValue, TargetValue.asBool]
      case bool b =>
        cases b
        · cases hr : eval env right with
          | none => simp [translate, targetEval, eval, hl, hr, ihl, ihr, Value.asBool, TargetValue.ofValue,
              TargetValue.asBool]
          | some rightValue =>
            cases rightValue <;>
              simp [translate, targetEval, eval, hl, hr, ihl, ihr, Value.asBool, TargetValue.ofValue,
                TargetValue.asBool, Option.bind_some]
        · simp [translate, targetEval, eval, hl, ihl, ihr, Value.asBool, TargetValue.ofValue, TargetValue.asBool,
            Option.bind_some]
  | cmp op left right ihl ihr =>
    cases hl : eval env left with
    | none => simp [translate, targetEval, eval, hl, ihl, ihr]
    | some leftValue =>
      cases hr : eval env right with
      | none => simp [translate, targetEval, eval, hl, hr, ihl, ihr]
      | some rightValue =>
        cases leftValue <;> cases rightValue <;>
          simp only [translate, targetEval, eval, hl, hr, ihl, ihr, Option.map_some, Option.bind_some] <;>
          unfold targetCompare evalCompare TargetValue.ofValue <;>
          cases op <;>
          simp [TargetValue.toValue, TargetValue.extEq, TargetValue.asInt, TargetValue.asBool,
            Value.extEq, Value.asInt, Value.asBool, Function.comp, Option.bind_some]
  | contains collection element ihl ihr =>
    cases hc : eval env collection with
    | none => simp [translate, targetEval, eval, hc, ihl, ihr]
    | some collectionValue =>
      cases he : eval env element with
      | none => simp [translate, targetEval, eval, hc, he, ihl, ihr]
      | some elementValue =>
        cases collectionValue <;> cases elementValue <;>
          simp only [translate, targetEval, eval, hc, he, ihl, ihr, Option.map_some, Option.bind_some] <;>
          unfold targetContains evalContains TargetValue.ofValue <;>
          simp [TargetValue.toValue, Value.extEq, Function.comp, Option.bind_some]
  | size collection ih =>
    cases hc : eval env collection with
    | none => simp [translate, targetEval, eval, hc, ih]
    | some collectionValue =>
      cases collectionValue <;>
        simp only [translate, targetEval, eval, hc, ih, Option.map_some, Option.bind_some] <;>
        unfold targetSize evalSize TargetValue.ofValue <;>
        simp [TargetValue.toValue, Function.comp, Option.bind_some]

/-- The scalar SMT fragment has no set-valued constructor or set operation. -/
def TargetExpr.isScalar : TargetExpr → Bool
  | .litSetInt _ | .litSetStr _ | .litSetBool _ => false
  | .contains _ _ | .size _ => false
  | .var _ | .litInt _ | .litStr _ | .litBool _ => true
  | .not operand => operand.isScalar
  | .and left right => left.isScalar && right.isScalar
  | .or left right => left.isScalar && right.isScalar
  | .cmp _ left right => left.isScalar && right.isScalar

end Rails.PolicyExpression
