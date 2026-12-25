import Rails.TraceRefinement
import Rails.LeaveApprovalRefinement

/-!
Phase 5: Assume-guarantee Gem contracts and compositional abstraction soundness
(`∀ impl, SatisfiesContract impl C → α(Traces_Rails(impl)) ⊆ Traces_Quint`).

Formalization boundary:
- Proved in Lean:
  1. `GemContract` / `SatisfiesContract`: behavioral contract (state invariant,
     precondition, postcondition, frame condition) separating a Rails host
     application from opaque Ruby/C/Rust Gem implementations.
  2. `gemContract_weakForwardSimulation`, `gemContract_trace_inclusion`, and
     `gemContract_transfers_safety`: conditional compositional refinement and
     safety transfer over arbitrary finite executions (`Executes`) for ANY Gem
     implementation satisfying its contract.
  3. `pairGem_satisfies_pairContract`: compositional combination of two
     independent Gems over disjoint state slices.
  4. `violated_contract_breaks_safety_exists`: constructive proof that dropping
     the contract assumption allows a faulty Gem to break system safety,
     establishing why runtime Contract Testing is required for unproved Gems.
  5. Concrete instantiation connecting `Rails.LeaveApprovalRefinement` with an
     opaque JSON serializer Gem contract (`JsonSerializerContract`), proved
     independent of whether the runtime uses `json` 2.18, `json` 3.2, or another
     encoder.
  6. `failedToolRun_rejected`, `externalEvidenceGate_not_kernel_checked`, and
     `toolRun_binds_rejects_changed_output_digest`: a recorded external
     verifier run is accepted only with exit status 0, an external trust
     record, nonempty argv/digests, and unchanged binding digests. This is a
     structural gate over registry data, not a replay of CBMC/Kani.
- Not claimed:
  1. That any real C/Ruby Gem implementation satisfies its contract inside the
     Lean kernel; real Gem compliance is checked externally via Contract Testing
     (`test/gem_contract_test.rb`) and trace validation.
-/

namespace Rails.GemContract

open Rails.TraceRefinement

/-- Opaque black-box implementation of a Gem operation. Its internal Ruby/C/Rust
    code is not inspected by the host refinement proof. -/
structure GemImpl (GemState Arg Ret Err : Type) where
  call : GemState → Arg → GemState × Except Err Ret

/-- Declared effect boundary of a Gem/external API call: normal return, raised
    exceptions, side effects, nondeterminism, and callbacks. A `pure` frame is
    the only frame that may be composed as a return-only operation. -/
structure EffectFrame where
  normalReturn : Bool
  exceptions : List String
  sideEffects : List String
  nondeterministic : Bool
  callbacks : List String
  deriving Repr, DecidableEq

def EffectFrame.pure : EffectFrame :=
  { normalReturn := true, exceptions := [], sideEffects := [], nondeterministic := false, callbacks := [] }

/-- A frame is pure when no exception, side effect, nondeterminism, or callback
    is declared. This is a syntactic property of the declared boundary, not a
    claim that the real Gem is pure. -/
def EffectFrame.IsPure (frame : EffectFrame) : Prop :=
  frame.normalReturn = true ∧ frame.exceptions = [] ∧ frame.sideEffects = [] ∧
  frame.nondeterministic = false ∧ frame.callbacks = []

theorem EffectFrame.pure_isPure : EffectFrame.pure.IsPure := by
  simp [EffectFrame.IsPure, EffectFrame.pure]

/-- Two independent effect boundaries compose by appending their exception,
    side-effect, and callback lists; nondeterminism is inherited by either. -/
def EffectFrame.combine (left right : EffectFrame) : EffectFrame :=
  { normalReturn := left.normalReturn && right.normalReturn
    exceptions := left.exceptions ++ right.exceptions
    sideEffects := left.sideEffects ++ right.sideEffects
    nondeterministic := left.nondeterministic || right.nondeterministic
    callbacks := left.callbacks ++ right.callbacks }

theorem EffectFrame.combine_side_effects_length (left right : EffectFrame) :
    (left.combine right).sideEffects.length = left.sideEffects.length + right.sideEffects.length := by
  simp [EffectFrame.combine]

/-- Composition of two pure effect boundaries is pure. This is the formal
    counterpart of registering two independent return-only Gems. -/
theorem EffectFrame.combine_pure_isPure (left right : EffectFrame)
    (hLeft : left.IsPure) (hRight : right.IsPure) : (left.combine right).IsPure := by
  rcases hLeft with ⟨ln, le, ls, lnd, lc⟩
  rcases hRight with ⟨rn, re, rs, rnd, rc⟩
  simp [EffectFrame.IsPure, EffectFrame.combine, ln, le, ls, lnd, lc, rn, re, rs, rnd, rc]

/-- A frame with a declared side effect is not pure. The registry uses this
    property as the formal counterpart of rejecting a `proved_return_only`
    claim for an effectful dependency. -/
theorem EffectFrame.side_effect_not_pure (frame : EffectFrame) (effect : String)
    (member : effect ∈ frame.sideEffects) : ¬ frame.IsPure := by
  intro pure
  have empty : frame.sideEffects = [] := pure.2.2.1
  rw [empty] at member
  simp at member

/-- A record binding a named Gem operation to a lockfile version, contract
    digest, and (for C/Rust) native verifier. This is the machine-checkable
    part of "the contract is tied to the version that was reviewed". -/
structure DependencyBinding where
  gem : String
  operation : String
  gemVersion : String
  lockfileDigest : String
  contractDigest : String
  nativeTool : Option String

/-- Version binding succeeds only when the reviewed version and both artifact
    digests are unchanged. Equality of the remaining fields is deliberately not
    part of the relation. -/
def DependencyBinding.matches (expected actual : DependencyBinding) : Prop :=
  actual.gem = expected.gem ∧
  actual.operation = expected.operation ∧
  actual.gemVersion = expected.gemVersion ∧
  actual.lockfileDigest = expected.lockfileDigest ∧
  actual.contractDigest = expected.contractDigest

theorem dependencyBinding_matches_self (binding : DependencyBinding) :
    binding.matches binding := by
  simp [DependencyBinding.matches]

-- ---------------------------------------------------------------------------
-- External verifier tool-run records (#21)
-- ---------------------------------------------------------------------------

/-- A recorded native verifier run consumed from the dependency registry. The
    digest strings are opaque here: Lean does not hash files or replay a
    CBMC/Kani/Verus certificate. Digest equality is what binds the record to a
    source tree and an FFI boundary that the registry checked externally. -/
structure NativeToolRun where
  tool : String
  toolVersion : String
  language : String
  command : List String
  exitStatus : Int
  outputDigest : String
  certificateDigest : String
  sourceDigest : String
  ffiBoundaryDigest : String
  trustKind : String
  deriving Repr, DecidableEq

/-- Structural acceptance gate for external verifier evidence. It requires a
    zero exit status, an external (not kernel) trust record, nonempty argv,
    and nonempty digests. Passing this gate is still external trust, not a
    Lean-kernel-checked proof. -/
def NativeToolRun.ExternalEvidenceGate (run : NativeToolRun) : Prop :=
  run.exitStatus = 0 ∧
  run.trustKind = "external_tool_not_kernel_checked" ∧
  run.command ≠ [] ∧
  run.outputDigest ≠ "" ∧
  run.certificateDigest ≠ "" ∧
  run.sourceDigest ≠ "" ∧
  run.ffiBoundaryDigest ≠ ""

/-- A nonzero exit status can never satisfy the external evidence gate. -/
theorem failedToolRun_rejected (run : NativeToolRun) (hExit : run.exitStatus ≠ 0) :
    ¬ run.ExternalEvidenceGate := by
  intro h
  exact hExit h.1

/-- An accepted external tool run cannot claim that the Lean kernel checked it. -/
theorem externalEvidenceGate_not_kernel_checked (run : NativeToolRun)
    (h : run.ExternalEvidenceGate) : run.trustKind ≠ "kernel_checked" := by
  intro hk
  have hTrust : run.trustKind = "external_tool_not_kernel_checked" := h.2.1
  rw [hk] at hTrust
  exact (by decide : (("kernel_checked" : String) ≠ "external_tool_not_kernel_checked")) hTrust

/-- An accepted external tool run records a concrete verifier argv. -/
theorem externalEvidenceGate_has_nonempty_command (run : NativeToolRun)
    (h : run.ExternalEvidenceGate) : run.command ≠ [] :=
  h.2.2.1

/-- Two tool-run records bind only when the executable surface, version,
    language, argv, and all digests are unchanged. -/
def NativeToolRun.binds (expected actual : NativeToolRun) : Prop :=
  actual.tool = expected.tool ∧
  actual.toolVersion = expected.toolVersion ∧
  actual.language = expected.language ∧
  actual.command = expected.command ∧
  actual.outputDigest = expected.outputDigest ∧
  actual.certificateDigest = expected.certificateDigest ∧
  actual.sourceDigest = expected.sourceDigest ∧
  actual.ffiBoundaryDigest = expected.ffiBoundaryDigest

theorem toolRun_binds_self (run : NativeToolRun) : run.binds run := by
  simp [NativeToolRun.binds]

/-- A changed output digest breaks tool-run binding, so a certificate cannot be
    silently reused after the captured verifier output changes. -/
theorem toolRun_binds_rejects_changed_output_digest (expected actual : NativeToolRun)
    (h : actual.outputDigest ≠ expected.outputDigest) : ¬ expected.binds actual := by
  intro hb
  exact h hb.2.2.2.2.1

/-- Behavioral contract of a Gem dependency: internal invariant, caller
    precondition, postcondition over `(g, arg, g', res)`, frame condition, and
    the declared effect boundary. -/
structure GemContract (GemState Arg Ret Err : Type) where
  inv : GemState → Prop
  pre : GemState → Arg → Prop
  post : GemState → Arg → GemState → Except Err Ret → Prop
  frame : GemState → GemState → Prop
  effect : EffectFrame

/-- A concrete Gem implementation satisfies a contract if every call made under
    the invariant and precondition preserves the invariant and satisfies both
    postcondition and frame condition. -/
def SatisfiesContract {GemState Arg Ret Err : Type}
    (impl : GemImpl GemState Arg Ret Err)
    (contract : GemContract GemState Arg Ret Err) : Prop :=
  ∀ g arg,
    contract.inv g →
    contract.pre g arg →
    let res := impl.call g arg
    contract.inv res.1 ∧ contract.post g arg res.1 res.2 ∧ contract.frame g res.1

/-- Combined state of a Rails host application and an external Gem. -/
structure ComposedState (AppState GemState : Type) where
  app : AppState
  gem : GemState

/-- Host application parameterized by an external Gem. The host interacts with
    the Gem only through `impl.call` while enforcing `contract.pre`. -/
structure HostWithGem (AppState GemState Arg Ret Err Label : Type) where
  internalStep : AppState → GemState → AppState → GemState → Prop
  visibleStep : AppState → Arg → Except Err Ret → Label → AppState → Prop
  callPre : GemState → Arg → Prop

/-- Concrete labeled transition system formed by linking `host` with a concrete
    Gem implementation `impl`. -/
def HostWithGem.concreteSystem
    {AppState GemState Arg Ret Err Label : Type}
    (host : HostWithGem AppState GemState Arg Ret Err Label)
    (impl : GemImpl GemState Arg Ret Err) :
    System (ComposedState AppState GemState) (TraceEvent Label) where
  step c event c' :=
    match event with
    | .internal => host.internalStep c.app c.gem c'.app c'.gem
    | .visible label =>
        ∃ arg,
          host.callPre c.gem arg ∧
          let gemOut := impl.call c.gem arg
          c'.gem = gemOut.1 ∧
          host.visibleStep c.app arg gemOut.2 label c'.app

/-- Proof obligations connecting `host` to an abstract Quint system using ONLY
    the Gem's contract `contract` (never inspecting any concrete `impl`). -/
structure HostRefinesUnderContract
    {AppState GemState Arg Ret Err Label AbstractState : Type}
    (host : HostWithGem AppState GemState Arg Ret Err Label)
    (contract : GemContract GemState Arg Ret Err)
    (abstract : System AbstractState Label)
    (α : AppState → AbstractState) where
  callPre_implies_contractPre :
    ∀ g arg, contract.inv g → host.callPre g arg → contract.pre g arg
  internal_preserves :
    ∀ a g a' g',
      contract.inv g →
      host.internalStep a g a' g' →
      contract.inv g' ∧ α a' = α a
  visible_simulates_under_contract :
    ∀ a g arg g' ret label a',
      contract.inv g →
      contract.pre g arg →
      contract.inv g' →
      contract.post g arg g' ret →
      contract.frame g g' →
      host.visibleStep a arg ret label a' →
      abstract.step (α a) label (α a')

/-- Main assume-guarantee theorem: any concrete Gem implementation satisfying
    `contract` induces a `WeakForwardSimulation` from the linked Rails+Gem
    system to the abstract Quint system. -/
theorem gemContract_weakForwardSimulation
    {AppState GemState Arg Ret Err Label AbstractState : Type}
    {host : HostWithGem AppState GemState Arg Ret Err Label}
    {contract : GemContract GemState Arg Ret Err}
    {abstract : System AbstractState Label}
    {α : AppState → AbstractState}
    (hHost : HostRefinesUnderContract host contract abstract α)
    (impl : GemImpl GemState Arg Ret Err)
    (hImpl : SatisfiesContract impl contract) :
    WeakForwardSimulation
      (host.concreteSystem impl)
      abstract
      (fun c a => contract.inv c.gem ∧ α c.app = a) := by
  refine ⟨?_, ?_⟩
  · intro cBefore aBefore cAfter hRel hStep
    rcases hRel with ⟨hInv, hProj⟩
    have ⟨hInvAfter, hProjAfter⟩ := hHost.internal_preserves _ _ _ _ hInv hStep
    exact ⟨hInvAfter, hProjAfter.trans hProj⟩
  · intro cBefore aBefore label cAfter hRel hStep
    rcases hRel with ⟨hInv, hProj⟩
    rcases hStep with ⟨arg, hCallPre, hGemEq, hVis⟩
    have hPre := hHost.callPre_implies_contractPre cBefore.gem arg hInv hCallPre
    have hGuar := hImpl cBefore.gem arg hInv hPre
    rcases hGuar with ⟨hInv', hPost', hFrame'⟩
    have hAbsStep := hHost.visible_simulates_under_contract
      cBefore.app cBefore.gem arg (impl.call cBefore.gem arg).1 (impl.call cBefore.gem arg).2
      label cAfter.app hInv hPre hInv' hPost' hFrame' hVis
    rw [hProj] at hAbsStep
    refine ⟨α cAfter.app, hAbsStep, ?_, rfl⟩
    simpa [hGemEq] using hInv'

/-- Trace inclusion `α(Traces_Rails(impl)) ⊆ Traces_Quint`: every finite visible
    trace of `host.concreteSystem impl` is a valid trace of `abstract`,
    conditioned on `SatisfiesContract impl contract`. -/
theorem gemContract_trace_inclusion
    {AppState GemState Arg Ret Err Label AbstractState : Type}
    {host : HostWithGem AppState GemState Arg Ret Err Label}
    {contract : GemContract GemState Arg Ret Err}
    {abstract : System AbstractState Label}
    {α : AppState → AbstractState}
    (hHost : HostRefinesUnderContract host contract abstract α)
    (impl : GemImpl GemState Arg Ret Err)
    (hImpl : SatisfiesContract impl contract)
    {events : List (TraceEvent Label)}
    {c₀ cₙ : ComposedState AppState GemState}
    (hInitInv : contract.inv c₀.gem)
    (hExec : Executes (host.concreteSystem impl) events c₀ cₙ) :
    Executes abstract (visibleTrace events) (α c₀.app) (α cₙ.app) ∧
    contract.inv cₙ.gem := by
  obtain ⟨aAfter, hAbsExec, hInvAfter, hProjAfter⟩ :=
    weakForwardSimulation_executes (gemContract_weakForwardSimulation hHost impl hImpl)
      ⟨hInitInv, rfl⟩ hExec
  rw [← hProjAfter] at hAbsExec
  exact ⟨hAbsExec, hInvAfter⟩

/-- Conditional safety transfer: any safety predicate proved on the Quint
    abstract system transfers to the concrete Rails+Gem system whenever the
    Gem satisfies its contract. -/
theorem gemContract_transfers_safety
    {AppState GemState Arg Ret Err Label AbstractState : Type}
    {host : HostWithGem AppState GemState Arg Ret Err Label}
    {contract : GemContract GemState Arg Ret Err}
    {abstract : System AbstractState Label}
    {α : AppState → AbstractState}
    (hHost : HostRefinesUnderContract host contract abstract α)
    (impl : GemImpl GemState Arg Ret Err)
    (hImpl : SatisfiesContract impl contract)
    (safe : List Label → Prop)
    (hAbstractSafe : ∀ labels a a', Executes abstract labels a a' → safe labels)
    {events : List (TraceEvent Label)}
    {c₀ cₙ : ComposedState AppState GemState}
    (hInitInv : contract.inv c₀.gem)
    (hExec : Executes (host.concreteSystem impl) events c₀ cₙ) :
    safe (visibleTrace events) :=
  weakForwardSimulation_preserves_trace_safety
    (gemContract_weakForwardSimulation hHost impl hImpl)
    safe hAbstractSafe ⟨hInitInv, rfl⟩ hExec

-- ---------------------------------------------------------------------------
-- Multi-Gem composition on disjoint state slices
-- ---------------------------------------------------------------------------

/-- Dispatching to either Gem 1 or Gem 2 on disjoint state `G1 × G2`. -/
def pairGemImpl {G1 A1 R1 E1 G2 A2 R2 E2 : Type}
    (impl1 : GemImpl G1 A1 R1 E1)
    (impl2 : GemImpl G2 A2 R2 E2) :
    GemImpl (G1 × G2) (Sum A1 A2) (Sum R1 R2) (Sum E1 E2) where
  call
    | (g1, g2), .inl a1 =>
        let out := impl1.call g1 a1
        ((out.1, g2),
          match out.2 with
          | .ok r => .ok (.inl r)
          | .error e => .error (.inl e))
    | (g1, g2), .inr a2 =>
        let out := impl2.call g2 a2
        ((g1, out.1),
          match out.2 with
          | .ok r => .ok (.inr r)
          | .error e => .error (.inr e))

def pairGemContract {G1 A1 R1 E1 G2 A2 R2 E2 : Type}
    (c1 : GemContract G1 A1 R1 E1)
    (c2 : GemContract G2 A2 R2 E2) :
    GemContract (G1 × G2) (Sum A1 A2) (Sum R1 R2) (Sum E1 E2) where
  inv g := c1.inv g.1 ∧ c2.inv g.2
  pre g
    | .inl a1 => c1.pre g.1 a1
    | .inr a2 => c2.pre g.2 a2
  post g arg g' res :=
    match arg with
    | .inl a1 =>
        g'.2 = g.2 ∧
        match res with
        | .ok (.inl r1) => c1.post g.1 a1 g'.1 (.ok r1)
        | .error (.inl e1) => c1.post g.1 a1 g'.1 (.error e1)
        | _ => False
    | .inr a2 =>
        g'.1 = g.1 ∧
        match res with
        | .ok (.inr r2) => c2.post g.2 a2 g'.2 (.ok r2)
        | .error (.inr e2) => c2.post g.2 a2 g'.2 (.error e2)
        | _ => False
  frame g g' := (c1.frame g.1 g'.1 ∧ g'.2 = g.2) ∨ (g'.1 = g.1 ∧ c2.frame g.2 g'.2)
  effect := c1.effect.combine c2.effect

/-- Two independent Gems that each satisfy their contract compose into a
    combined system satisfying `pairGemContract` without inspecting either
    Gem's implementation. -/
theorem pairGem_satisfies_pairContract {G1 A1 R1 E1 G2 A2 R2 E2 : Type}
    {impl1 : GemImpl G1 A1 R1 E1} {c1 : GemContract G1 A1 R1 E1}
    {impl2 : GemImpl G2 A2 R2 E2} {c2 : GemContract G2 A2 R2 E2}
    (h1 : SatisfiesContract impl1 c1)
    (h2 : SatisfiesContract impl2 c2) :
    SatisfiesContract (pairGemImpl impl1 impl2) (pairGemContract c1 c2) := by
  intro ⟨g1, g2⟩ arg ⟨hInv1, hInv2⟩ hPre
  cases arg with
  | inl a1 =>
      have hOut := h1 g1 a1 hInv1 hPre
      rcases hOut with ⟨hInv1', hPost1', hFrame1'⟩
      refine ⟨⟨hInv1', hInv2⟩, ⟨rfl, ?_⟩, Or.inl ⟨hFrame1', rfl⟩⟩
      cases hRes : (impl1.call g1 a1).2 with
      | ok r1 => simpa [pairGemImpl, hRes] using hPost1'
      | error e1 => simpa [pairGemImpl, hRes] using hPost1'
  | inr a2 =>
      have hOut := h2 g2 a2 hInv2 hPre
      rcases hOut with ⟨hInv2', hPost2', hFrame2'⟩
      refine ⟨⟨hInv1, hInv2'⟩, ⟨rfl, ?_⟩, Or.inr ⟨rfl, hFrame2'⟩⟩
      cases hRes : (impl2.call g2 a2).2 with
      | ok r2 => simpa [pairGemImpl, hRes] using hPost2'
      | error e2 => simpa [pairGemImpl, hRes] using hPost2'

-- ---------------------------------------------------------------------------
-- Concrete instantiation: Rails LeaveApproval + opaque JSON Serializer Gem
-- ---------------------------------------------------------------------------

/-- Response payload serialized by an external JSON Gem (`json` 2.18 / 3.2 / `oj`). -/
structure ResponsePayload where
  status : Nat
  usedDays : Nat
  deriving Repr, BEq, DecidableEq

/-- Canonical parser specification used by the JSON serializer contract:
    any valid JSON encoder must emit text that parses back to the exact payload. -/
structure JsonCodecSpec where
  decode : String → Option ResponsePayload

/-- Contract for a stateless JSON serializer Gem: given any `ResponsePayload`,
    it succeeds with a string that round-trips through `codec.decode` without
    mutating host or gem state. -/
def jsonSerializerContract (codec : JsonCodecSpec) :
    GemContract Unit ResponsePayload String String where
  inv _ := True
  pre _ _ := True
  post _ payload _ res :=
    match res with
    | .ok encoded => codec.decode encoded = some payload
    | .error _ => False
  frame _ _ := True
  effect := EffectFrame.pure

/-- Visible label pairing a `Rails.LeaveApprovalRefinement.VisibleEvent` with
    the JSON string produced by the external serializer Gem. -/
structure SerializedVisibleEvent where
  event : Rails.LeaveApprovalRefinement.VisibleEvent
  encodedJson : String
  deriving Repr, BEq, DecidableEq

def eventPayload : Rails.LeaveApprovalRefinement.VisibleEvent → ResponsePayload
  | .create _ _ _ status usedAfter _ => ⟨status, usedAfter⟩
  | .approve _ _ status usedAfter _ => ⟨status, usedAfter⟩

/-- Rails leave-approval host linked with an opaque JSON serializer Gem. -/
def leaveApprovalWithJsonHost (totalDays : Nat) :
    HostWithGem
      (Rails.LeaveApprovalRefinement.ConcreteState totalDays)
      Unit
      ResponsePayload
      String
      String
      SerializedVisibleEvent where
  internalStep c _ c' _ :=
    Rails.LeaveApprovalRefinement.ConcreteStep totalDays c .internal c'
  callPre _ _ := True
  visibleStep c payload res label c' :=
    payload = eventPayload label.event ∧
    res = .ok label.encodedJson ∧
    Rails.LeaveApprovalRefinement.ConcreteStep totalDays c (.visible label.event) c'

/-- Abstract Quint system augmented with the JSON contract's round-trip
    observation guarantee (`codec.decode encodedJson = some payload`). -/
def abstractLeaveWithJsonSystem (totalDays : Nat) (codec : JsonCodecSpec) :
    System Rails.ApplicationWorld.State SerializedVisibleEvent where
  step a label a' :=
    Rails.LeaveApprovalRefinement.QuintStep totalDays a label.event a' ∧
    codec.decode label.encodedJson = some (eventPayload label.event)

theorem leaveApprovalWithJson_refines_under_contract
    (totalDays : Nat) (codec : JsonCodecSpec) :
    HostRefinesUnderContract
      (leaveApprovalWithJsonHost totalDays)
      (jsonSerializerContract codec)
      (abstractLeaveWithJsonSystem totalDays codec)
      Rails.LeaveApprovalRefinement.ConcreteState.world where
  callPre_implies_contractPre _ _ _ _ := trivial
  internal_preserves c _ c' _ _ hStep := by
    have hRel := (Rails.LeaveApprovalRefinement.railsConcreteRefinesQuint totalDays).internal_stutters
      (concreteBefore := c) (abstractBefore := c.world) (concreteAfter := c') rfl hStep
    exact ⟨trivial, hRel⟩
  visible_simulates_under_contract c _ payload _ res label c' _ _ _ hPost _ hVis := by
    rcases hVis with ⟨hPayload, hResEq, hStep⟩
    have ⟨aAfter, hQuintStep, hWorldEq⟩ :=
      (Rails.LeaveApprovalRefinement.railsConcreteRefinesQuint totalDays).visible_simulates
        (concreteBefore := c) (abstractBefore := c.world) (concreteAfter := c') rfl hStep
    subst hWorldEq
    subst hPayload
    rw [hResEq] at hPost
    exact ⟨hQuintStep, hPost⟩

/-- Trace safety predicate: every visible event is transaction-safe AND its
    serialized JSON decodes back to the exact `(status, usedDays)` pair. -/
def serializedTraceSafe (codec : JsonCodecSpec) (labels : List SerializedVisibleEvent) : Prop :=
  Rails.LeaveApprovalRefinement.visibleEventsTransactionSafe (labels.map SerializedVisibleEvent.event) ∧
  ∀ label ∈ labels, codec.decode label.encodedJson = some (eventPayload label.event)

theorem abstractLeaveWithJson_preserves_safety
    (totalDays : Nat) (codec : JsonCodecSpec)
    (labels : List SerializedVisibleEvent)
    (a a' : Rails.ApplicationWorld.State)
    (hExec : Executes (abstractLeaveWithJsonSystem totalDays codec) labels a a') :
    serializedTraceSafe codec labels := by
  induction hExec with
  | nil _ =>
      refine ⟨?_, ?_⟩
      · intro ev hMem; cases hMem
      · intro l hMem; cases hMem
  | @cons label rest initial middle final hStep _ ih =>
      rcases hStep with ⟨hQStep, hDec⟩
      have hSingleSafe :=
        (Rails.LeaveApprovalRefinement.quintStep_preserves_invariants_and_safe_effects
          totalDays initial middle label.event hQStep).2
      refine ⟨?_, ?_⟩
      · intro ev hMem
        simp only [List.map_cons, List.mem_cons] at hMem
        rcases hMem with rfl | hTail
        · exact hSingleSafe
        · exact ih.1 ev hTail
      · intro l hMem
        rcases List.mem_cons.mp hMem with rfl | hTail
        · exact hDec
        · exact ih.2 l hTail

/-- Compositional soundness for Rails + any JSON Gem: for EVERY concrete JSON
    encoder satisfying `jsonSerializerContract codec`, every finite execution
    refines the abstract Quint model and preserves transaction safety, balance
    invariant (`usedDays ≤ totalDays`), and JSON round-trip fidelity. -/
theorem leaveApprovalWithJson_compositional_soundness
    (totalDays : Nat) (codec : JsonCodecSpec)
    (jsonImpl : GemImpl Unit ResponsePayload String String)
    (hJson : SatisfiesContract jsonImpl (jsonSerializerContract codec))
    {events : List (TraceEvent SerializedVisibleEvent)}
    {c₀ cₙ : ComposedState (Rails.LeaveApprovalRefinement.ConcreteState totalDays) Unit}
    (hExec : Executes ((leaveApprovalWithJsonHost totalDays).concreteSystem jsonImpl) events c₀ cₙ) :
    Executes (abstractLeaveWithJsonSystem totalDays codec)
      (visibleTrace events) c₀.app.world cₙ.app.world ∧
    serializedTraceSafe codec (visibleTrace events) ∧
    cₙ.app.world.usedDays ≤ totalDays := by
  have hIncl := gemContract_trace_inclusion
    (leaveApprovalWithJson_refines_under_contract totalDays codec)
    jsonImpl hJson trivial hExec
  have hSafe := abstractLeaveWithJson_preserves_safety
    totalDays codec (visibleTrace events) c₀.app.world cₙ.app.world hIncl.1
  exact ⟨hIncl.1, hSafe, cₙ.app.withinTotal⟩

-- ---------------------------------------------------------------------------
-- Negative theorem: dropping the contract assumption breaks safety
-- ---------------------------------------------------------------------------

/-- Minimal concrete codec for the negative counterexample witness. -/
def simplePayloadCodec : JsonCodecSpec where
  decode s :=
    if s == "{\"status\":201,\"used_days\":0}" then some ⟨201, 0⟩
    else if s == "{\"status\":200,\"used_days\":999}" then some ⟨200, 999⟩
    else none

/-- A faulty JSON Gem that always emits a hardcoded corrupted JSON payload. -/
def faultyJsonGem : GemImpl Unit ResponsePayload String String where
  call _ _ := ((), .ok "{\"status\":200,\"used_days\":999}")

theorem faultyJsonGem_violates_contract :
    ¬ SatisfiesContract faultyJsonGem (jsonSerializerContract simplePayloadCodec) := by
  intro hSat
  have h := (hSat () ⟨201, 0⟩ trivial trivial).2.1
  simp [faultyJsonGem, jsonSerializerContract, simplePayloadCodec] at h

/-- Constructive proof that without `SatisfiesContract`, a misbehaving Gem
    produces an observable trace violating `serializedTraceSafe` even when the
    Rails host application itself behaves properly. -/
theorem violated_contract_breaks_safety_exists :
    ∃ (impl : GemImpl Unit ResponsePayload String String)
      (c₀ c₁ : ComposedState (Rails.LeaveApprovalRefinement.ConcreteState 4) Unit)
      (ev : SerializedVisibleEvent),
      ¬ SatisfiesContract impl (jsonSerializerContract simplePayloadCodec) ∧
      ((leaveApprovalWithJsonHost 4).concreteSystem impl).step c₀ (.visible ev) c₁ ∧
      ¬ serializedTraceSafe simplePayloadCodec [ev] := by
  let world0 : Rails.ApplicationWorld.State :=
    { usedDays := 0, requests := [], approvedRequestIds := [] }
  let c0App : Rails.LeaveApprovalRefinement.ConcreteState 4 :=
    { world := world0
      transactionStore := 0
      effectLog := []
      lastStatus := 0
      withinTotal := by decide
      positiveRequests := by intro r hMem; cases hMem }
  let cfg := Rails.LeaveApprovalRefinement.fixedCreateConfig 4 0 2
  let stepRes := Rails.ApplicationWorld.create cfg 1 "k1" world0
  let effects := (Rails.LeaveApproval.creationEffects true true false true).map
    Rails.LeaveApproval.effectLabel
  let c1App : Rails.LeaveApprovalRefinement.ConcreteState 4 :=
    { world := stepRes.1
      transactionStore := 0
      effectLog := effects
      lastStatus := Rails.QuintCorrespondence.applicationStatusNumber stepRes.2
      withinTotal := by decide
      positiveRequests := by
        intro r hMem
        have hReqs : stepRes.1.requests =
            [{ id := 1, requestedDays := 2, idempotencyKey := "k1" }] := by decide
        rw [hReqs] at hMem
        simp only [List.mem_singleton] at hMem
        subst hMem
        decide }
  let visEv : Rails.LeaveApprovalRefinement.VisibleEvent :=
    .create 1 2 "k1"
      (Rails.QuintCorrespondence.applicationStatusNumber stepRes.2)
      stepRes.1.usedDays effects
  let serEv : SerializedVisibleEvent :=
    { event := visEv, encodedJson := "{\"status\":200,\"used_days\":999}" }
  refine ⟨faultyJsonGem, ⟨c0App, ()⟩, ⟨c1App, ()⟩, serEv,
    faultyJsonGem_violates_contract, ?_, ?_⟩
  · refine ⟨eventPayload visEv, trivial, rfl, rfl, rfl, ?_⟩
    refine ⟨by decide, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [Rails.LeaveApprovalRefinement.createConsistent, world0, c0App,
      Rails.RequestCreation.findByKey]
  · intro hSafe
    have hDec := hSafe.2 serEv (List.mem_cons_self)
    have hPayload : eventPayload visEv = ⟨201, 0⟩ := by decide
    rw [hPayload] at hDec
    simp [serEv, simplePayloadCodec] at hDec

end Rails.GemContract
