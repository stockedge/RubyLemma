import Rails.PolicyTranslation

set_option linter.unusedSimpArgs false

/-!
# AXON-01: independent Policy IR translation certificates

This module defines a small, fail-closed certificate checker for a translation
from the canonical policy IR (`Rails.PolicyExpression.Expr`) to the Ruby target
AST (`Rails.PolicyExpression.TargetExpr`).  The checker is deliberately
separate from `translate` and `to_ruby`: it consumes the supplied input AST,
output AST, type environment, and certificate, and never calls a generator.

## Scope

The checked fragment is the Boolean policy fragment:

* Boolean variables (`var`),
* Boolean literals (`true` / `false`),
* negation,
* short-circuit conjunction and disjunction.

Comparisons, set operations, membership, size, non-Boolean literals, unknown
rules, missing or duplicate type entries, non-Boolean variable types, and
mismatched AST/certificate bindings are rejected.

## Observation relation and evaluators

`check_sound` relates the canonical evaluator `evalBool` to the independent
target evaluator `targetEvalBool` for every environment compatible with the
checked type environment.  Both evaluators are total pure functions:

* a normal Boolean result is `some true` or `some false`;
* a short-circuited right operand is not evaluated by either evaluator;
* an unbound variable or non-Bool value is `none` in Lean (the Ruby reference
  evaluator raises `UnboundVariable` / `TypeMismatch`);
* there is no exception, undefined, or non-termination semantics in this
  Bool-variable/negation/AND/OR fragment.  The checker rejects syntax outside
  that fragment rather than claiming a property about it.

The theorem is about the two AST evaluators only.  It does not prove that the
Ruby printer, Ripper-based readback, Ruby parser, or MRI implements the target
AST semantics.  The Ruby binding in `lib/rails_formal/policy_certificate.rb`
reloads the generated Ruby artifact and records that remaining trust boundary
explicitly; it never promotes the AST theorem to a real-machine guarantee.
-/

namespace Rails.PolicyCertificate

open Rails.PolicyExpression

/-- A finite variable-type environment.  Duplicate names are rejected by
`TypeEnv.valid`. -/
structure TypeEnv where
  entries : List (String × Ty)
  deriving DecidableEq, Repr, Inhabited

/-- Look up a variable type without relying on any generated typing state. -/
def TypeEnv.lookup : TypeEnv → String → Option Ty
  | ⟨[]⟩, _ => none
  | ⟨(name, ty) :: rest⟩, target =>
    if target = name then some ty else TypeEnv.lookup ⟨rest⟩ target

/-- Variable names in a type environment must be unique. -/
def TypeEnv.nodupNames (env : TypeEnv) : Bool :=
  (env.entries.map Prod.fst).eraseDups.length == env.entries.length

/-- This certificate fragment only admits Boolean variables. -/
def TypeEnv.valid (env : TypeEnv) : Bool :=
  env.nodupNames &&
    env.entries.all (fun entry => match entry.2 with | .bool => true | _ => false)

/-- Bridge the finite environment to the canonical typing layer. -/
def TypeEnv.toVarTypes (env : TypeEnv) : VarTypes :=
  fun name => env.lookup name

/-- An environment is eligible for a checked type environment when the type
environment is valid and the runtime value environment agrees with it in both
directions (`EnvCompatible`). -/
def EligibleEnv (types : TypeEnv) (env : Env) : Prop :=
  types.valid = true ∧ EnvCompatible env types.toVarTypes

/-- Certificate derivations for the supported Boolean fragment.  `unknown`
exists only so the checker can explicitly reject an unrecognised rule. -/
inductive Derivation where
  | var (name : String)
  | boolLit (value : Bool)
  | not (operand : Derivation)
  | and (left right : Derivation)
  | or (left right : Derivation)
  | unknown (ruleName : String)
  deriving DecidableEq, Repr, Inhabited

/-- A certificate binds the exact input AST, output AST, type environment, and
derivation tree.  There is no self-asserted success field: acceptance is the
result of `check`, not data supplied by the producer. -/
structure Certificate where
  types : TypeEnv
  source : Expr
  target : TargetExpr
  derivation : Derivation
  deriving DecidableEq, Repr, Inhabited

/-- Independent structural checking rules.  No serializer or translator is
called. -/
def checkDerivation (types : TypeEnv) (input : Expr) (output : TargetExpr) :
    Derivation → Bool
  | .var name =>
    match input, output with
    | .var inputName, .var outputName =>
      inputName == name && outputName == name &&
        decide (types.lookup name = some .bool)
    | _, _ => false
  | .boolLit value =>
    match input, output with
    | .lit (.bool inputValue), .litBool outputValue =>
      inputValue == value && outputValue == value
    | _, _ => false
  | .not operand =>
    match input, output with
    | .not inputOperand, .not outputOperand =>
      checkDerivation types inputOperand outputOperand operand
    | _, _ => false
  | .and left right =>
    match input, output with
    | .and inputLeft inputRight, .and outputLeft outputRight =>
      checkDerivation types inputLeft outputLeft left &&
        checkDerivation types inputRight outputRight right
    | _, _ => false
  | .or left right =>
    match input, output with
    | .or inputLeft inputRight, .or outputLeft outputRight =>
      checkDerivation types inputLeft outputLeft left &&
        checkDerivation types inputRight outputRight right
    | _, _ => false
  | .unknown _ => false

/-- Top-level certificate checker.  The supplied input/output/type environment
and the certificate bindings must all agree; the certificate cannot be reused
for a different expression, different target AST, or different type
environment. -/
def check (types : TypeEnv) (input : Expr) (output : TargetExpr)
    (cert : Certificate) : Bool :=
  decide (cert.types = types) &&
    decide (cert.source = input) &&
    decide (cert.target = output) &&
    types.valid &&
    checkDerivation types input output cert.derivation

/-- The target evaluator of the Boolean fragment, matching the canonical
`evalBool` observation shape. -/
def targetEvalBool (env : String → Option TargetValue) (expression : TargetExpr) : Option Bool :=
  (targetEval env expression).bind TargetValue.asBool

/-! ## Kernel lemmas -/

theorem translate_untranslate (target : TargetExpr) :
    translate (untranslate target) = target := by
  induction target with
  | var name => rfl
  | litInt value => rfl
  | litStr value => rfl
  | litBool value => rfl
  | litSetInt values => rfl
  | litSetStr values => rfl
  | litSetBool values => rfl
  | not operand ih => simp [untranslate, translate, ih]
  | and left right ihl ihr => simp [untranslate, translate, ihl, ihr]
  | or left right ihl ihr => simp [untranslate, translate, ihl, ihr]
  | cmp op left right ihl ihr => simp [untranslate, translate, ihl, ihr]
  | contains collection element ihl ihr => simp [untranslate, translate, ihl, ihr]
  | size collection ih => simp [untranslate, translate, ih]

theorem checkDerivation_untranslate (types : TypeEnv) (input : Expr)
    (output : TargetExpr) (derivation : Derivation)
    (h : checkDerivation types input output derivation = true) :
    untranslate output = input := by
  induction derivation generalizing input output with
  | var name =>
    cases input with
    | var inputName =>
      cases output with
      | var outputName =>
        simp only [checkDerivation, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        simp [untranslate, h.1.1, h.1.2]
      | _ => simp [checkDerivation] at h
    | _ => simp [checkDerivation] at h
  | boolLit value =>
    cases input with
    | lit literal =>
      cases literal <;> cases output <;> simp_all [checkDerivation, untranslate]
    | _ => simp [checkDerivation] at h
  | not operand ih =>
    cases input with
    | not inputOperand =>
      cases output with
      | not outputOperand =>
        simp only [checkDerivation] at h
        simp [untranslate, ih inputOperand outputOperand h]
      | _ => simp [checkDerivation] at h
    | _ => simp [checkDerivation] at h
  | and left right ihl ihr =>
    cases input with
    | and inputLeft inputRight =>
      cases output with
      | and outputLeft outputRight =>
        simp only [checkDerivation, Bool.and_eq_true] at h
        simp [untranslate, ihl inputLeft outputLeft h.1, ihr inputRight outputRight h.2]
      | _ => simp [checkDerivation] at h
    | _ => simp [checkDerivation] at h
  | or left right ihl ihr =>
    cases input with
    | or inputLeft inputRight =>
      cases output with
      | or outputLeft outputRight =>
        simp only [checkDerivation, Bool.and_eq_true] at h
        simp [untranslate, ihl inputLeft outputLeft h.1, ihr inputRight outputRight h.2]
      | _ => simp [checkDerivation] at h
    | _ => simp [checkDerivation] at h
  | unknown ruleName => simp [checkDerivation] at h

theorem checkDerivation_wellTyped (types : TypeEnv) (input : Expr)
    (output : TargetExpr) (derivation : Derivation)
    (h : checkDerivation types input output derivation = true) :
    WellTyped types.toVarTypes input := by
  induction derivation generalizing input output with
  | var name =>
    cases input with
    | var inputName =>
      cases output with
      | var outputName =>
        simp only [checkDerivation, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        have hname : inputName = name := h.1.1
        have hty : types.lookup name = some .bool := h.2
        simp [WellTyped, typeOf, TypeEnv.toVarTypes, hname, hty]
      | _ => simp [checkDerivation] at h
    | _ => simp [checkDerivation] at h
  | boolLit value =>
    cases input with
    | lit literal =>
      cases literal <;> cases output <;> simp_all [checkDerivation, WellTyped, typeOf, Ty.ofValue]
    | _ => simp [checkDerivation] at h
  | not operand ih =>
    cases input with
    | not inputOperand =>
      cases output with
      | not outputOperand =>
        simp only [checkDerivation] at h
        have hb : typeOf types.toVarTypes inputOperand = some .bool :=
          ih inputOperand outputOperand h
        simp [WellTyped, typeOf, hb]
      | _ => simp [checkDerivation] at h
    | _ => simp [checkDerivation] at h
  | and left right ihl ihr =>
    cases input with
    | and inputLeft inputRight =>
      cases output with
      | and outputLeft outputRight =>
        simp only [checkDerivation, Bool.and_eq_true] at h
        have hl : typeOf types.toVarTypes inputLeft = some .bool :=
          ihl inputLeft outputLeft h.1
        have hr : typeOf types.toVarTypes inputRight = some .bool :=
          ihr inputRight outputRight h.2
        simp [WellTyped, typeOf, hl, hr]
      | _ => simp [checkDerivation] at h
    | _ => simp [checkDerivation] at h
  | or left right ihl ihr =>
    cases input with
    | or inputLeft inputRight =>
      cases output with
      | or outputLeft outputRight =>
        simp only [checkDerivation, Bool.and_eq_true] at h
        have hl : typeOf types.toVarTypes inputLeft = some .bool :=
          ihl inputLeft outputLeft h.1
        have hr : typeOf types.toVarTypes inputRight = some .bool :=
          ihr inputRight outputRight h.2
        simp [WellTyped, typeOf, hl, hr]
      | _ => simp [checkDerivation] at h
    | _ => simp [checkDerivation] at h
  | unknown ruleName => simp [checkDerivation] at h

/-- Soundness of the independent checker: if `check` accepts a certificate,
then for every environment compatible with the checked type environment, both
independent evaluators return the same normal Boolean observation.  Neither
`none`-equals-`none` nor an out-of-scope construct is accepted as a proof. -/
theorem check_sound (types : TypeEnv) (input : Expr) (output : TargetExpr)
    (cert : Certificate) (hcheck : check types input output cert = true)
    (env : Env) (heligible : EligibleEnv types env) :
    ∃ b : Bool,
      evalBool env input = some b ∧
      targetEvalBool (targetEnvOf env) output = some b := by
  unfold check at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨_hcertTypes, _hcertSource⟩, _hcertTarget⟩, _hvalid⟩, hderiv⟩
  have hwell := checkDerivation_wellTyped types input output cert.derivation hderiv
  have huntranslate := checkDerivation_untranslate types input output cert.derivation hderiv
  have hout : output = translate input := by
    calc
      output = translate (untranslate output) := (translate_untranslate output).symm
      _ = translate input := by rw [huntranslate]
  obtain ⟨value, hvalue, hty⟩ :=
    eval_type_sound env types.toVarTypes heligible.2 input .bool hwell
  rcases Ty.ofValue_bool_iff.mp hty with ⟨b, rfl⟩
  refine ⟨b, ?_, ?_⟩
  · simp [evalBool, hvalue, Value.asBool]
  · unfold targetEvalBool
    rw [hout, translate_eval_preserved, hvalue]
    rfl

/-- Equality form of `check_sound` for callers that compare the two `Option
Bool` observations directly.  Because `check_sound` supplies a witness `b`,
both sides are `some b` and `none = none` is never used as evidence. -/
theorem check_sound_eq (types : TypeEnv) (input : Expr) (output : TargetExpr)
    (cert : Certificate) (hcheck : check types input output cert = true)
    (env : Env) (heligible : EligibleEnv types env) :
    evalBool env input = targetEvalBool (targetEnvOf env) output := by
  obtain ⟨b, hb, htarget⟩ := check_sound types input output cert hcheck env heligible
  rw [hb, htarget]

/-! ## Concrete positive and negative examples -/

abbrev sampleTypes : TypeEnv := ⟨[("a", .bool), ("b", .bool)]⟩

abbrev sampleEnv : Env :=
  fun name =>
    if name = "a" then some (.bool true)
    else if name = "b" then some (.bool false)
    else none

example : EligibleEnv sampleTypes sampleEnv := by
  constructor
  · decide
  · constructor
    · intro name ty h
      by_cases ha : name = "a"
      · subst ha
        simp [sampleTypes, TypeEnv.toVarTypes, TypeEnv.lookup] at h
        exact ⟨.bool true, by simp [sampleEnv], h⟩
      · by_cases hb : name = "b"
        · subst hb
          simp [sampleTypes, TypeEnv.toVarTypes, TypeEnv.lookup, ha] at h
          exact ⟨.bool false, by simp [sampleEnv, ha], h⟩
        · simp [sampleTypes, TypeEnv.toVarTypes, TypeEnv.lookup, ha, hb] at h
    · intro name value h
      by_cases ha : name = "a"
      · subst ha
        simp [sampleEnv] at h
        cases h
        simp [sampleTypes, TypeEnv.toVarTypes, TypeEnv.lookup, Ty.ofValue]
      · by_cases hb : name = "b"
        · subst hb
          simp [sampleEnv, ha] at h
          cases h
          simp [sampleTypes, TypeEnv.toVarTypes, TypeEnv.lookup, ha, Ty.ofValue]
        · simp [sampleEnv, ha, hb] at h

example : check sampleTypes
    (.and (.var "a") (.not (.var "b")))
    (.and (.var "a") (.not (.var "b")))
    ⟨sampleTypes, .and (.var "a") (.not (.var "b")),
     .and (.var "a") (.not (.var "b")), .and (.var "a") (.not (.var "b"))⟩ = true := by
  simp [check, checkDerivation, TypeEnv.valid, TypeEnv.nodupNames, TypeEnv.lookup, sampleTypes] <;> decide

/-- AND → OR is rejected even when the output AST is otherwise well-formed. -/
example : check sampleTypes
    (.and (.var "a") (.var "b"))
    (.or (.var "a") (.var "b"))
    ⟨sampleTypes, .and (.var "a") (.var "b"),
     .or (.var "a") (.var "b"), .and (.var "a") (.var "b")⟩ = false := by
  simp [check, checkDerivation, TypeEnv.valid, TypeEnv.nodupNames, TypeEnv.lookup, sampleTypes] <;> decide

/-- A certificate for one input cannot be reused for a different input. -/
example : check sampleTypes
    (.or (.var "a") (.var "b"))
    (.and (.var "a") (.var "b"))
    ⟨sampleTypes, .and (.var "a") (.var "b"),
     .and (.var "a") (.var "b"), .and (.var "a") (.var "b")⟩ = false := by
  simp [check, checkDerivation, TypeEnv.valid, TypeEnv.nodupNames, TypeEnv.lookup, sampleTypes] <;> decide

/-- Unknown rules and unsupported syntax are rejected. -/
example : check sampleTypes
    (.var "a") (.var "a")
    ⟨sampleTypes, .var "a", .var "a", .unknown "mystery_rule"⟩ = false := by
  simp [check, checkDerivation, TypeEnv.valid, TypeEnv.nodupNames, TypeEnv.lookup, sampleTypes] <;> decide

example : check sampleTypes
    (.cmp .eq (.var "a") (.var "b"))
    (.var "a")
    ⟨sampleTypes, .cmp .eq (.var "a") (.var "b"), .var "a", .var "a"⟩ = false := by
  simp [check, checkDerivation, TypeEnv.valid, TypeEnv.nodupNames, TypeEnv.lookup, sampleTypes] <;> decide

example : check sampleTypes (.var "missing") (.var "missing")
    ⟨sampleTypes, .var "missing", .var "missing", .var "missing"⟩ = false := by
  simp [check, checkDerivation, TypeEnv.valid, TypeEnv.nodupNames, TypeEnv.lookup, sampleTypes] <;> decide

end Rails.PolicyCertificate
