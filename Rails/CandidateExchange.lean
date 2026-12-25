import Rails.PolicyCertificate

/-!
# AXON-04: provider-independent candidate checking and retry selection

The candidate generator is replaceable, while the AXON-01 checker
`Rails.PolicyCertificate.check` and its soundness theorem
`Rails.PolicyCertificate.check_sound` stay unchanged.

This module makes two small facts explicit:

* provider-route metadata is not an input to the fixed checker, so the
  unchanged soundness theorem applies to every route;
* retry selection can only return a candidate whose recorded verdict is
  `accepted`; rejected or failed attempts are never adopted.

It does not model LLM behavior, prompt text, network retries, or Ruby runtime
semantics.
-/

namespace Rails.CandidateExchange

open Rails.PolicyExpression
open Rails.PolicyCertificate

inductive ProviderRoute where
  | lightweightLlm
  | highEndLlm
  | deterministicTransformer
  deriving DecidableEq, Repr, Inhabited

/-- Provider route metadata is deliberately not an input to the fixed checker. -/
def routeCheck (route : ProviderRoute) (types : TypeEnv) (input : Expr)
    (output : TargetExpr) (cert : Certificate) : Bool :=
  let _ := route
  check types input output cert

theorem routeCheck_eq_check (route : ProviderRoute) (types : TypeEnv)
    (input : Expr) (output : TargetExpr) (cert : Certificate) :
    routeCheck route types input output cert = check types input output cert := by
  rfl

/-- Swapping the provider route does not require changing the soundness theorem:
the unchanged AXON-01 theorem applies to each route. -/
theorem routeCheck_sound (route : ProviderRoute) (types : TypeEnv)
    (input : Expr) (output : TargetExpr) (cert : Certificate)
    (hcheck : routeCheck route types input output cert = true)
    (env : Env) (heligible : EligibleEnv types env) :
    ∃ b : Bool,
      evalBool env input = some b ∧
      targetEvalBool (targetEnvOf env) output = some b := by
  have hfixed : check types input output cert = true := hcheck
  exact check_sound types input output cert hfixed env heligible

inductive AttemptVerdict where
  | accepted
  | rejected (reason : String)
  deriving DecidableEq, Repr, Inhabited

structure Attempt where
  provider : ProviderRoute
  verdict : AttemptVerdict
  deriving DecidableEq, Repr, Inhabited

/-- First-attempt selection returns only an accepted candidate route and skips
rejected attempts. -/
def firstAccepted : List Attempt → Option ProviderRoute
  | [] => none
  | attempt :: rest =>
    match attempt.verdict with
    | .accepted => some attempt.provider
    | .rejected _ => firstAccepted rest

theorem firstAccepted_only_from_accepted (attempts : List Attempt)
    (route : ProviderRoute) (h : firstAccepted attempts = some route) :
    ∃ attempt ∈ attempts,
      attempt.provider = route ∧ attempt.verdict = .accepted := by
  induction attempts with
  | nil => simp [firstAccepted] at h
  | cons attempt rest ih =>
    cases hv : attempt.verdict with
    | accepted =>
      simp [firstAccepted, hv] at h
      exact ⟨attempt, by simp, h, hv⟩
    | rejected reason =>
      simp [firstAccepted, hv] at h
      obtain ⟨found, hmem, hprovider, hverdict⟩ := ih h
      exact ⟨found, by simp [hmem], hprovider, hverdict⟩

/-- If every attempt is rejected, selection returns no candidate. -/
theorem all_rejected_returns_none (attempts : List Attempt)
    (h : ∀ attempt ∈ attempts, ∃ reason, attempt.verdict = .rejected reason) :
    firstAccepted attempts = none := by
  induction attempts with
  | nil => rfl
  | cons attempt rest ih =>
    obtain ⟨reason, hreason⟩ := h attempt (by simp)
    have hrest : ∀ other ∈ rest, ∃ r, other.verdict = .rejected r := by
      intro other hmem
      exact h other (by simp [hmem])
    simp [firstAccepted, hreason, ih hrest]

end Rails.CandidateExchange
