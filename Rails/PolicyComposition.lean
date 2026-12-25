import Rails.PolicyCertificate

set_option linter.unusedSimpArgs false

/-!
# AXON-02: composition of Policy IR normalization and Ruby target AST conversion

This module composes the two independent transformation stages used by the
Boolean policy pipeline:

1. `normalize` rewrites the canonical Policy IR `Expr` by removing adjacent
   double negations.  `normalize_evalBool` proves that this normalization
   preserves the canonical Boolean observation for every environment.
2. `Rails.PolicyCertificate.check_sound` / `check_sound_eq` already relate the
   normalized canonical expression to the independent Ruby target AST
   evaluator for every environment eligible under the checked `TypeEnv`.

The composite theorem `composite_sound` relates the original canonical
expression directly to the target AST evaluator.  It therefore requires the
exact intermediate expression (`normalize input = normalized`) that is bound
by the recorded input/output digests in the Ruby composition checker.

The module also proves the generic composition conditions for equivalence and
one-way forward refinement, proves that a missing precondition bridge leaves
the composition unresolved instead of silently succeeding, and proves that a
one-way refinement is not an equivalence.  Observation maps are composed
fail-closed: a dropped observation in a later stage yields `none`.

These theorems concern only the two Lean AST evaluators and the finite
observation-map / pre-post composition laws.  They do not prove the Ruby
printer, Ripper readback, Ruby parser, MRI runtime, or the externally checked
proofs delegated to issue #179.
-/

namespace Rails.PolicyComposition

open Rails.PolicyExpression
open Rails.PolicyCertificate

/-! ## Policy IR normalization -/

/-- Remove adjacent double negations in the Boolean fragment.  Non-Boolean
operators (`cmp`, `contains`, `size`) are left untouched and remain outside the
AXON Boolean fragment. -/
def normalize : Expr → Expr
  | .var name => .var name
  | .lit value => .lit value
  | .not operand =>
    match normalize operand with
    | .not inner => inner
    | other => .not other
  | .and left right => .and (normalize left) (normalize right)
  | .or left right => .or (normalize left) (normalize right)
  | .cmp op left right => .cmp op left right
  | .contains collection element => .contains collection element
  | .size collection => .size collection

private theorem optionMap_not_not (value : Option Bool) :
    (value.map (fun b => !b)).map (fun b => !b) = value := by
  cases value with
  | none => rfl
  | some b => cases b <;> rfl

/-- Normalization preserves the canonical Boolean observation exactly. -/
theorem normalize_evalBool (env : Env) (expression : Expr) :
    evalBool env (normalize expression) = evalBool env expression := by
  induction expression with
  | var name => rfl
  | lit value => rfl
  | not operand ih =>
    cases hn : normalize operand with
    | not inner =>
      have hinner : evalBool env (.not inner) = evalBool env operand := by
        rw [← hn]
        exact ih
      have hmap_inner : evalBool env (.not inner) =
          (evalBool env inner).map (fun b => !b) := evalBool_not env inner
      have hmap_operand : evalBool env (.not operand) =
          (evalBool env operand).map (fun b => !b) := evalBool_not env operand
      simp only [normalize, hn]
      rw [hmap_operand, ← hinner, hmap_inner, optionMap_not_not]
    | var name =>
      have hinner : evalBool env (.var name) = evalBool env operand := by
        rw [← hn]
        exact ih
      simp only [normalize, hn, evalBool_not]
      rw [hinner]
    | lit value =>
      have hinner : evalBool env (.lit value) = evalBool env operand := by
        rw [← hn]
        exact ih
      simp only [normalize, hn, evalBool_not]
      rw [hinner]
    | and left right =>
      have hinner : evalBool env (.and left right) = evalBool env operand := by
        rw [← hn]
        exact ih
      simp only [normalize, hn, evalBool_not]
      rw [hinner]
    | or left right =>
      have hinner : evalBool env (.or left right) = evalBool env operand := by
        rw [← hn]
        exact ih
      simp only [normalize, hn, evalBool_not]
      rw [hinner]
    | cmp op left right =>
      have hinner : evalBool env (.cmp op left right) = evalBool env operand := by
        rw [← hn]
        exact ih
      simp only [normalize, hn, evalBool_not]
      rw [hinner]
    | contains collection element =>
      have hinner : evalBool env (.contains collection element) = evalBool env operand := by
        rw [← hn]
        exact ih
      simp only [normalize, hn, evalBool_not]
      rw [hinner]
    | size collection =>
      have hinner : evalBool env (.size collection) = evalBool env operand := by
        rw [← hn]
        exact ih
      simp only [normalize, hn, evalBool_not]
      rw [hinner]
  | and left right ihl ihr =>
    simp only [normalize, evalBool_and]
    rw [ihl, ihr]
  | or left right ihl ihr =>
    simp only [normalize, evalBool_or]
    rw [ihl, ihr]
  | cmp op left right => rfl
  | contains collection element => rfl
  | size collection => rfl

/-! ## Relation directions and composition conditions -/

/-- Direction of a transformation-path observation relation. `equiv` asserts
both directions; `forwardRefines` asserts only the forward implication. -/
inductive RelationDirection where
  | equiv
  | forwardRefinement
  deriving DecidableEq, Repr, Inhabited

/-- Forward refinement of predicates over an observation domain. -/
def ForwardRefines {α : Type} (pre post : α → Prop) : Prop :=
  ∀ observation, pre observation → post observation

/-- Equivalence of predicates over an observation domain. -/
def Equivalent {α : Type} (pre post : α → Prop) : Prop :=
  ∀ observation, pre observation ↔ post observation

theorem equivalent_to_forward {α : Type} (pre post : α → Prop)
    (h : Equivalent pre post) : ForwardRefines pre post :=
  fun observation hpre => (h observation).mp hpre

theorem equivalent_symm {α : Type} (pre post : α → Prop)
    (h : Equivalent pre post) : Equivalent post pre :=
  fun observation => (h observation).symm

/-- Composition of two forward refinements with an explicit precondition
bridge.  The bridge is a required side condition; without it the composition
is not derivable and is left unresolved by the checker. -/
theorem compose_forward {α : Type} (pre₁ mid post₂ pre₂ : α → Prop)
    (h₁ : ForwardRefines pre₁ mid)
    (hbridge : ∀ observation, mid observation → pre₂ observation)
    (h₂ : ForwardRefines pre₂ post₂) :
    ForwardRefines pre₁ post₂ := by
  intro observation hpre₁
  exact h₂ observation (hbridge observation (h₁ observation hpre₁))

/-- Composition of two equivalences with a bidirectional precondition bridge
remains an equivalence. -/
theorem compose_equiv {α : Type} (pre₁ mid post₂ pre₂ : α → Prop)
    (h₁ : Equivalent pre₁ mid)
    (hbridge : ∀ observation, mid observation ↔ pre₂ observation)
    (h₂ : Equivalent pre₂ post₂) :
    Equivalent pre₁ post₂ := by
  intro observation
  constructor
  · intro hpre₁
    exact (h₂ observation).mp ((hbridge observation).mp ((h₁ observation).mp hpre₁))
  · intro hpost₂
    exact (h₁ observation).mpr ((hbridge observation).mpr ((h₂ observation).mpr hpost₂))

/-- Equivalence composed with a one-way forward refinement is only a forward
refinement; the converse direction is not claimed. -/
theorem compose_equiv_forward {α : Type} (pre₁ mid post₂ pre₂ : α → Prop)
    (h₁ : Equivalent pre₁ mid)
    (hbridge : ∀ observation, mid observation → pre₂ observation)
    (h₂ : ForwardRefines pre₂ post₂) :
    ForwardRefines pre₁ post₂ :=
  compose_forward pre₁ mid post₂ pre₂
    (equivalent_to_forward pre₁ mid h₁) hbridge h₂

/-- Forward refinement composed with an equivalence is only a forward
refinement. -/
theorem compose_forward_equiv {α : Type} (pre₁ mid post₂ pre₂ : α → Prop)
    (h₁ : ForwardRefines pre₁ mid)
    (hbridge : ∀ observation, mid observation → pre₂ observation)
    (h₂ : Equivalent pre₂ post₂) :
    ForwardRefines pre₁ post₂ :=
  compose_forward pre₁ mid post₂ pre₂ h₁ hbridge
    (equivalent_to_forward pre₂ post₂ h₂)

/-- Direction composition: only equivalence composed with equivalence is an
equivalence; any one-way refinement makes the composite one-way. -/
def composeDirection : RelationDirection → RelationDirection → RelationDirection
  | .equiv, .equiv => .equiv
  | _, _ => .forwardRefinement

theorem composeDirection_eq_equiv_iff (first second : RelationDirection) :
    composeDirection first second = .equiv ↔
      first = .equiv ∧ second = .equiv := by
  cases first <;> cases second <;> decide

/-- A one-way forward refinement is concretely not an equivalence: every
natural number refines `True`, but the converse fails at `1`. -/
theorem forward_refinement_is_not_equivalent :
    ForwardRefines (fun n : Nat => n = 0) (fun _ => True) ∧
      ¬ Equivalent (fun n : Nat => n = 0) (fun _ => True) := by
  constructor
  · intro n _; trivial
  · intro h
    have hzero : (fun n : Nat => n = 0) 1 := (h 1).mpr trivial
    simp at hzero

/-- A later precondition not implied by an earlier postcondition leaves the
composite claim unresolved.  Each stage is forward-correct on its own, but the
bridge fails at `0` and the composite conclusion fails there too. -/
theorem unresolved_without_precondition_bridge :
    let stage₁pre : Nat → Prop := fun n => n = 0
    let stage₁post : Nat → Prop := fun n => n = 0
    let stage₂pre : Nat → Prop := fun n => n = 1
    let stage₂post : Nat → Prop := fun n => n = 1
    ForwardRefines stage₁pre stage₁post ∧
      ForwardRefines stage₂pre stage₂post ∧
      ¬ (∀ n, stage₁post n → stage₂pre n) ∧
      ¬ ForwardRefines stage₁pre stage₂post := by
  intro stage₁pre stage₁post stage₂pre stage₂post
  have h₁ : ForwardRefines (fun n : Nat => n = 0) (fun n : Nat => n = 0) := by
    intro n hn; exact hn
  have h₂ : ForwardRefines (fun n : Nat => n = 1) (fun n : Nat => n = 1) := by
    intro n hn; exact hn
  refine ⟨h₁, h₂, ?_, ?_⟩
  · intro hbridge
    have h1 : (0 : Nat) = 1 := hbridge 0 rfl
    simp at h1
  · intro hcompose
    have h1 : (0 : Nat) = 1 := hcompose 0 rfl
    simp at h1

/-! ## Observation maps composed fail-closed -/

abbrev ObservationId := String

/-- A partial mapping from source observation names to target observation
names.  Duplicate/missing entries are rejected by the checker. -/
abbrev ObservationMap := List (ObservationId × ObservationId)

def ObservationMap.lookup (map : ObservationMap) (source : ObservationId) :
    Option ObservationId :=
  match map with
  | [] => none
  | (candidate, target) :: rest =>
    if candidate = source then some target else ObservationMap.lookup rest source

def composeObservationOne (first second : ObservationMap) (source : ObservationId) :
    Option ObservationId :=
  match first.lookup source with
  | none => none
  | some middle => second.lookup middle

/-- Compose two observation maps over the required source observations.  If
any required observation has no stage-1 mapping or its intermediate name has no
stage-2 mapping, composition fails (`none`) instead of dropping the item. -/
def composeObservationMap : List ObservationId → ObservationMap → ObservationMap →
    Option ObservationMap
  | [], _, _ => some []
  | source :: rest, first, second =>
    match composeObservationOne first second source with
    | none => none
    | some target =>
      match composeObservationMap rest first second with
      | none => none
      | some pairs => some ((source, target) :: pairs)

theorem composeObservationMap_covers
    (required : List ObservationId) (first second : ObservationMap)
    (composed : ObservationMap)
    (h : composeObservationMap required first second = some composed) :
    ∀ source ∈ required, ∃ middle target,
      first.lookup source = some middle ∧ second.lookup middle = some target := by
  induction required generalizing composed with
  | nil => intro source hsource; cases hsource
  | cons head tail ih =>
    simp only [composeObservationMap] at h
    cases hone : composeObservationOne first second head with
    | none =>
      rw [hone] at h
      simp at h
    | some target =>
      rw [hone] at h
      cases htail : composeObservationMap tail first second with
      | none =>
        rw [htail] at h
        simp at h
      | some tailPairs =>
        rw [htail] at h
        simp only [Option.some.injEq] at h
        intro source hsource
        cases hsource with
        | head =>
          cases hfirst : first.lookup head with
          | none => simp [composeObservationOne, hfirst] at hone
          | some middle =>
            have hsec : second.lookup middle = some target := by
              simpa [composeObservationOne, hfirst] using hone
            exact ⟨middle, target, rfl, hsec⟩
        | tail =>
          rename_i hmem
          exact ih tailPairs htail source hmem

/-- If a later stage drops the mapping for an intermediate observation, the
composite observation map is `none`. -/
theorem composeObservationMap_none_of_dropped
    (required : List ObservationId) (first second : ObservationMap)
    (source : ObservationId) (middle : ObservationId)
    (hmember : source ∈ required)
    (hfirst : first.lookup source = some middle)
    (hsecond : second.lookup middle = none) :
    composeObservationMap required first second = none := by
  induction required with
  | nil => cases hmember
  | cons head tail ih =>
    simp only [composeObservationMap]
    by_cases hhead : head = source
    · rw [hhead]
      simp [composeObservationOne, hfirst, hsecond]
    · have hmemtail : source ∈ tail := by
        cases hmember with
        | head => exact absurd rfl hhead
        | tail =>
          rename_i htail
          exact htail
      have hnone := ih hmemtail
      cases hone : composeObservationOne first second head with
      | none => rfl
      | some target => simp [hone, hnone]

/-! ## Composite soundness of the concrete two-stage pipeline -/

/-- One-way target-to-source soundness corollary.  This theorem does not
assert the reverse (source-to-target) direction and must not be classified as
an equivalence by the composition checker. -/
theorem check_sound_forward
    (types : TypeEnv) (input : Expr) (output : TargetExpr)
    (cert : Certificate) (hcheck : check types input output cert = true)
    (env : Env) (heligible : EligibleEnv types env) :
    ∀ b : Bool,
      targetEvalBool (targetEnvOf env) output = some b →
      evalBool env input = some b := by
  intro b htarget
  obtain ⟨witness, hsource, htargetWitness⟩ :=
    check_sound types input output cert hcheck env heligible
  rw [htargetWitness] at htarget
  cases htarget
  exact hsource

/-- End-to-end composition for the concrete two-stage pipeline:
Policy IR normalization followed by the independent AXON-01 certificate for
conversion to the target AST.  The middle expression is bound explicitly by
`normalize input = normalized`, matching the intermediate artifact digest check
in `lib/rails_formal/policy_composition.rb`. -/
theorem composite_sound
    (types : TypeEnv) (input normalized : Expr) (output : TargetExpr)
    (hnormalize : normalize input = normalized)
    (cert : Certificate)
    (hcheck : check types normalized output cert = true)
    (env : Env) (heligible : EligibleEnv types env) :
    ∃ b : Bool,
      evalBool env input = some b ∧
        targetEvalBool (targetEnvOf env) output = some b := by
  have hnorm : evalBool env normalized = evalBool env input := by
    rw [← hnormalize]
    exact normalize_evalBool env input
  obtain ⟨b, hsource, htarget⟩ :=
    check_sound types normalized output cert hcheck env heligible
  exact ⟨b, by rw [← hnorm]; exact hsource, htarget⟩

/-- Equality form of the composite theorem. -/
theorem composite_sound_eq
    (types : TypeEnv) (input normalized : Expr) (output : TargetExpr)
    (hnormalize : normalize input = normalized)
    (cert : Certificate)
    (hcheck : check types normalized output cert = true)
    (env : Env) (heligible : EligibleEnv types env) :
    evalBool env input = targetEvalBool (targetEnvOf env) output := by
  obtain ⟨b, hsource, htarget⟩ :=
    composite_sound types input normalized output hnormalize cert hcheck env heligible
  rw [hsource, htarget]

/-! ## Concrete positive and negative examples -/

abbrev sampleTypes : TypeEnv := ⟨[("a", .bool), ("b", .bool)]⟩

example : normalize (.not (.not (.and (.var "a") (.var "b")))) =
    .and (.var "a") (.var "b") := by
  decide

example : normalize (.not (.not (.not (.var "a")))) = .not (.var "a") := by
  decide

example : composeObservationMap
    ["policy_ir.bool.value", "policy_ir.bool.definedness"]
    [("policy_ir.bool.value", "normalized.value"),
     ("policy_ir.bool.definedness", "normalized.definedness")]
    [("normalized.value", "ruby.value"),
     ("normalized.definedness", "ruby.definedness")] =
    some [("policy_ir.bool.value", "ruby.value"),
          ("policy_ir.bool.definedness", "ruby.definedness")] := by
  decide

/-- Dropping the intermediate `definedness` mapping makes composition fail. -/
example : composeObservationMap
    ["policy_ir.bool.value", "policy_ir.bool.definedness"]
    [("policy_ir.bool.value", "normalized.value"),
     ("policy_ir.bool.definedness", "normalized.definedness")]
    [("normalized.value", "ruby.value")] = none := by
  decide

end Rails.PolicyComposition
