import ML50.Semantics

namespace ML50

/-- Unidirectional refinement vs bidirectional equivalence are kept strictly distinct (#88). -/
def UnidirectionalPreserves (profSrc profDst : SemanticProfile) (fuel : Nat)
    (eSrc eDst : Expr) (P : Env → Val → Prop) : Prop :=
  ∀ env v, eval profSrc fuel env eSrc = .ok v → P env v →
    ∃ v', eval profDst fuel env eDst = .ok v' ∧ P env v'

def BidirectionalEquiv (profSrc profDst : SemanticProfile) (fuel : Nat)
    (eSrc eDst : Expr) : Prop :=
  ∀ env,
    (∃ v, eval profSrc fuel env eSrc = .ok v ∧ eval profDst fuel env eDst = .ok v)

/-- Divergence requires independent evidence. A timeout alone only yields exhausted. -/
inductive Observation where
  | returned (v : Val)
  | raised (kind : ErrKind)
  | exhausted
  | diverged

def observe : Outcome → Observation
  | .ok v => .returned v
  | .err .outOfFuel => .exhausted
  | .err k => .raised k

/-- A relation permits multiple observations for the same input. -/
abbrev Behavior := Env → Observation → Prop

def runBehavior (prof : SemanticProfile) (fuel : Nat) (e : Expr) : Behavior :=
  fun env o => observe (eval prof fuel env e) = o

/-- Target choices must be allowed by the source. Require a live target and
valid successful source observations throughout a nonempty domain. -/
def RefinesOn (domain : List Env) (valid : Val → Prop) (src dst : Behavior) : Prop :=
  domain ≠ [] ∧ ∀ env, env ∈ domain →
    (∃ o, dst env o) ∧
    (∀ o, dst env o → src env o) ∧
    (∀ o, src env o → ∃ v, o = .returned v ∧ valid v)

def EquivalentOn (domain : List Env) (valid : Val → Prop) (src dst : Behavior) : Prop :=
  RefinesOn domain valid src dst ∧ RefinesOn domain valid dst src

theorem rejects_failed_run {domain : List Env} {valid : Val → Prop} {src dst : Behavior}
    {env : Env} (inDomain : env ∈ domain) {o : Observation} (seen : src env o)
    (failed : ∀ v, o ≠ .returned v) : ¬ RefinesOn domain valid src dst := by
  intro h
  obtain ⟨v, eq, _⟩ := (h.2 env inDomain).2.2 o seen
  exact failed v eq

end ML50
