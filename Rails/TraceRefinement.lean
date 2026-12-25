/-!
Generic trace-refinement lemmas for deterministic or nondeterministic systems.

These theorems are parametric in the concrete and abstract transition relations.
They do not claim that Rails, Ruby, or SQL executions satisfy a particular
simulation relation; each application must prove that relation separately.
-/

namespace Rails.TraceRefinement

universe u v w x

/-- A labeled transition system. Labels are the observable events recorded in
    a trace, such as an HTTP result or a database/effect event. -/
structure System (State : Type u) (Label : Type v) where
  step : State → Label → State → Prop

/-- A concrete runtime may perform internal transitions that are not exposed
    by the abstract model. `visible` transitions are retained in the trace. -/
inductive TraceEvent (Label : Type v) where
  | internal
  | visible (label : Label)
  deriving DecidableEq

/-- A finite execution whose labels are observed in order. -/
inductive Executes {State : Type u} {Label : Type v}
    (system : System State Label) : List Label → State → State → Prop
  | nil (state : State) : Executes system [] state state
  | cons {label : Label} {labels : List Label} {initial middle final : State}
      (head : system.step initial label middle)
      (tail : Executes system labels middle final) :
      Executes system (label :: labels) initial final

/-- A forward simulation preserves every concrete step and its observable
    label while relating the successor states. -/
structure ForwardSimulation {Concrete Abstract : Type u} {Label : Type v}
    (concrete : System Concrete Label) (abstract : System Abstract Label)
    (relates : Concrete → Abstract → Prop) where
  step_simulates : ∀ {concreteBefore abstractBefore label concreteAfter},
    relates concreteBefore abstractBefore →
    concrete.step concreteBefore label concreteAfter →
    ∃ abstractAfter,
      abstract.step abstractBefore label abstractAfter ∧
      relates concreteAfter abstractAfter

/-- Weak forward simulation permits concrete-only internal transitions that
    preserve the abstract state, while observable transitions must be matched
    by one abstract transition with the same label. This is a finite-trace
    safety relation; it says nothing about termination or fairness. -/
structure WeakForwardSimulation {Concrete Abstract : Type u} {Label : Type v}
    (concrete : System Concrete (TraceEvent Label))
    (abstract : System Abstract Label)
    (relates : Concrete → Abstract → Prop) where
  internal_stutters : ∀ {concreteBefore abstractBefore concreteAfter},
    relates concreteBefore abstractBefore →
    concrete.step concreteBefore .internal concreteAfter →
    relates concreteAfter abstractBefore
  visible_simulates : ∀ {concreteBefore abstractBefore label concreteAfter},
    relates concreteBefore abstractBefore →
    concrete.step concreteBefore (.visible label) concreteAfter →
    ∃ abstractAfter,
      abstract.step abstractBefore label abstractAfter ∧
      relates concreteAfter abstractAfter

/-- Remove runtime-only internal transitions from a concrete event trace. -/
def visibleTrace {Label : Type v} : List (TraceEvent Label) → List Label
  | [] => []
  | .internal :: events => visibleTrace events
  | .visible label :: events => label :: visibleTrace events

/-- A weak forward simulation maps every finite concrete execution to an
    abstract execution with the same visible observation trace. -/
theorem weakForwardSimulation_executes
    {Concrete Abstract : Type u} {Label : Type v}
    {concrete : System Concrete (TraceEvent Label)}
    {abstract : System Abstract Label}
    {relates : Concrete → Abstract → Prop}
    (simulation : WeakForwardSimulation concrete abstract relates)
    {events : List (TraceEvent Label)} {concreteBefore concreteAfter : Concrete}
    {abstractBefore : Abstract}
    (hRelated : relates concreteBefore abstractBefore)
    (hExecution : Executes concrete events concreteBefore concreteAfter) :
    ∃ abstractAfter,
      Executes abstract (visibleTrace events) abstractBefore abstractAfter ∧
      relates concreteAfter abstractAfter := by
  induction hExecution generalizing abstractBefore with
  | nil state =>
      exact ⟨abstractBefore, .nil abstractBefore, hRelated⟩
  | @cons event events initial middle final hStep hTail ih =>
      cases event with
      | internal =>
          obtain ⟨abstractAfter, hAbstractTail, hFinalRelated⟩ :=
            ih (simulation.internal_stutters hRelated hStep)
          exact ⟨abstractAfter, by simpa [visibleTrace] using hAbstractTail,
            hFinalRelated⟩
      | visible label =>
          obtain ⟨abstractMiddle, hAbstractStep, hMiddleRelated⟩ :=
            simulation.visible_simulates hRelated hStep
          obtain ⟨abstractAfter, hAbstractTail, hFinalRelated⟩ :=
            ih hMiddleRelated
          exact ⟨abstractAfter,
            by simpa [visibleTrace] using Executes.cons hAbstractStep hAbstractTail,
            hFinalRelated⟩

/-- Any safety property over visible finite traces transfers through a weak
    forward simulation, even when the concrete execution contains internal
    Ruby, framework, or database steps. -/
theorem weakForwardSimulation_preserves_trace_safety
    {Concrete Abstract : Type u} {Label : Type v}
    {concrete : System Concrete (TraceEvent Label)}
    {abstract : System Abstract Label}
    {relates : Concrete → Abstract → Prop}
    (simulation : WeakForwardSimulation concrete abstract relates)
    (safe : List Label → Prop)
    (hAbstractSafe : ∀ labels a a', Executes abstract labels a a' → safe labels)
    {events : List (TraceEvent Label)} {concreteBefore concreteAfter : Concrete}
    {abstractBefore : Abstract}
    (hRelated : relates concreteBefore abstractBefore)
    (hExecution : Executes concrete events concreteBefore concreteAfter) :
    safe (visibleTrace events) := by
  obtain ⟨abstractAfter, hAbstractExecution, _hFinalRelated⟩ :=
    weakForwardSimulation_executes simulation hRelated hExecution
  exact hAbstractSafe _ _ _ hAbstractExecution

/-- Step-wise forward simulation composes to equality of the complete finite
    observation trace. -/
theorem forwardSimulation_executes
    {Concrete Abstract : Type u} {Label : Type v}
    {concrete : System Concrete Label} {abstract : System Abstract Label}
    {relates : Concrete → Abstract → Prop}
    (simulation : ForwardSimulation concrete abstract relates)
    {labels : List Label} {concreteBefore concreteAfter : Concrete}
    {abstractBefore : Abstract}
    (hRelated : relates concreteBefore abstractBefore)
    (hExecution : Executes concrete labels concreteBefore concreteAfter) :
    ∃ abstractAfter,
      Executes abstract labels abstractBefore abstractAfter ∧
      relates concreteAfter abstractAfter := by
  induction hExecution generalizing abstractBefore with
  | nil state =>
      exact ⟨abstractBefore, .nil abstractBefore, hRelated⟩
  | @cons label labels initial middle final hStep hTail ih =>
      obtain ⟨abstractMiddle, hAbstractStep, hMiddleRelated⟩ :=
        simulation.step_simulates hRelated hStep
      obtain ⟨abstractAfter, hAbstractTail, hFinalRelated⟩ :=
        ih hMiddleRelated
      exact ⟨abstractAfter, .cons hAbstractStep hAbstractTail, hFinalRelated⟩

/-- Forward simulations compose, allowing a concrete Rails model to refine a
    Quint abstraction through an intermediate application semantics. -/
theorem composeForwardSimulation
    {Concrete Intermediate Abstract : Type u} {Label : Type v}
    {concrete : System Concrete Label}
    {intermediate : System Intermediate Label}
    {abstract : System Abstract Label}
    {concreteRelates : Concrete → Intermediate → Prop}
    {intermediateRelates : Intermediate → Abstract → Prop}
    (first : ForwardSimulation concrete intermediate concreteRelates)
    (second : ForwardSimulation intermediate abstract intermediateRelates) :
    ForwardSimulation concrete abstract (fun c a => ∃ i,
      concreteRelates c i ∧ intermediateRelates i a) := by
  refine ⟨?_⟩
  intro concreteBefore abstractBefore label concreteAfter hRelated hStep
  obtain ⟨intermediateBefore, hConcreteRelated, hIntermediateRelated⟩ := hRelated
  obtain ⟨intermediateAfter, hIntermediateStep, hConcreteAfterRelated⟩ :=
    first.step_simulates hConcreteRelated hStep
  obtain ⟨abstractAfter, hAbstractStep, hAbstractAfterRelated⟩ :=
    second.step_simulates hIntermediateRelated hIntermediateStep
  exact ⟨abstractAfter, hAbstractStep,
    ⟨intermediateAfter, hConcreteAfterRelated, hAbstractAfterRelated⟩⟩

/-- Any predicate over finite observation lists that holds for every abstract
    execution also holds for the matching concrete execution. -/
theorem forwardSimulation_preserves_trace_safety
    {Concrete Abstract : Type u} {Label : Type v}
    {concrete : System Concrete Label} {abstract : System Abstract Label}
    {relates : Concrete → Abstract → Prop}
    (simulation : ForwardSimulation concrete abstract relates)
    (safe : List Label → Prop)
    (hAbstractSafe : ∀ labels a a', Executes abstract labels a a' → safe labels)
    {labels : List Label} {concreteBefore concreteAfter : Concrete}
    {abstractBefore : Abstract}
    (hRelated : relates concreteBefore abstractBefore)
    (hExecution : Executes concrete labels concreteBefore concreteAfter) :
    safe labels := by
  obtain ⟨abstractAfter, hAbstractExecution, _hFinalRelated⟩ :=
    forwardSimulation_executes simulation hRelated hExecution
  exact hAbstractSafe labels abstractBefore abstractAfter hAbstractExecution

end Rails.TraceRefinement
