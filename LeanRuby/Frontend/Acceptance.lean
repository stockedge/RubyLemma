import LeanRuby.Frontend.Transpile
import LeanRuby.CoreToRuby.Proofs

/-!
# Frontend acceptance conditions and the Core → Ruby contract

`TranspileReport` records what the LCNF frontend accepted, skipped, erased, or left
uncertified. This file turns the acceptance rules into a predicate with proved
consequences and composes the (explicitly assumed, unproved) LCNF → Core
refinement premise with the proved Core → Ruby-AST theorem.

Boundary, stated as data rather than a claim:

* `TranspileReport.accepted` requires no skipped declarations, no theorems whose
  axiom closure is outside the standard axioms, an exact declaration inventory,
  unique Ruby-visible names, every erased `Prop` invariant to be listed in
  the caller-supplied contract, and no unproved semantic obligations.
* `LCNFRefinesCore` is a hypothesis, not a theorem. No proof relates Lean's LCNF
  evaluator to `evalCore`; it names exactly the obligation a future frontend
  proof would discharge.
* `compileProg_sound` only preserves successful Core evaluation. Core `.error`
  results, printer output, and real MRI execution remain outside this theorem.
  The report records these obligations and strict acceptance rejects them.
-/

namespace LeanRuby.Frontend

open LeanRuby.CoreToRuby

namespace TranspileReport

/-- Acceptance rule used by `FrontendEmitterValidation.acceptance` and this file.

`allowedPropInvariants` is the explicit `refinement_erasure_contract.json` list:
a type whose `Prop` invariant is erased at the Ruby boundary must be named there. -/
def accepted (report : TranspileReport) (allowedPropInvariants : List String := []) : Bool :=
  report.skippedDecls.isEmpty &&
    report.unverifiedTheorems.isEmpty &&
    report.unverifiedTheoremAxioms.isEmpty &&
    report.unprovedSemanticObligations.isEmpty &&
    decide (List.Perm (report.exportedDecls ++ report.helperDecls) report.programDecls) &&
    decide report.programDecls.Nodup &&
    report.unenforcedPropInvariantTypes.all (fun name => allowedPropInvariants.contains name)

theorem accepted_components (report : TranspileReport) (allowed : List String)
    (h : report.accepted allowed = true) :
    ((((((report.skippedDecls = [] ∧ report.unverifiedTheorems = []) ∧
      report.unverifiedTheoremAxioms = []) ∧ report.unprovedSemanticObligations = []) ∧
      List.Perm (report.exportedDecls ++ report.helperDecls) report.programDecls) ∧
      report.programDecls.Nodup) ∧
      (∀ name ∈ report.unenforcedPropInvariantTypes, name ∈ allowed)) := by
  simp only [accepted, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hskip, hthms⟩, hax⟩, hobligations⟩, hperm⟩, hnodup⟩, hall⟩
  refine ⟨⟨⟨⟨⟨⟨List.isEmpty_iff.mp hskip, List.isEmpty_iff.mp hthms⟩,
    List.isEmpty_iff.mp hax⟩, List.isEmpty_iff.mp hobligations⟩, hperm⟩, hnodup⟩, ?_⟩
  intro name hmem
  exact List.contains_iff_mem.mp ((List.all_eq_true.mp hall) name hmem)

theorem accepted_no_skipped (report : TranspileReport) (allowed : List String)
    (h : report.accepted allowed = true) : report.skippedDecls = [] :=
  (accepted_components report allowed h).1.1.1.1.1.1

theorem accepted_no_unverified_theorems (report : TranspileReport) (allowed : List String)
    (h : report.accepted allowed = true) : report.unverifiedTheorems = [] :=
  (accepted_components report allowed h).1.1.1.1.1.2

theorem accepted_no_unverified_axiom_evidence (report : TranspileReport) (allowed : List String)
    (h : report.accepted allowed = true) : report.unverifiedTheoremAxioms = [] :=
  (accepted_components report allowed h).1.1.1.1.2

theorem accepted_no_unproved_semantic_obligations (report : TranspileReport) (allowed : List String)
    (h : report.accepted allowed = true) : report.unprovedSemanticObligations = [] :=
  (accepted_components report allowed h).1.1.1.2

theorem accepted_program_inventory_matches (report : TranspileReport) (allowed : List String)
    (h : report.accepted allowed = true) :
    List.Perm (report.exportedDecls ++ report.helperDecls) report.programDecls :=
  (accepted_components report allowed h).1.1.2

theorem accepted_program_declarations_unique (report : TranspileReport) (allowed : List String)
    (h : report.accepted allowed = true) : report.programDecls.Nodup :=
  (accepted_components report allowed h).1.2

theorem duplicate_program_declarations_rejected (report : TranspileReport) (allowed : List String)
    (hdup : ¬ report.programDecls.Nodup) : report.accepted allowed = false := by
  simp [accepted, hdup]

/-- A nonempty semantic-obligation list can never pass strict acceptance. -/
theorem unproved_semantic_obligations_rejected
    (report : TranspileReport) (allowed : List String)
    (hunproved : report.unprovedSemanticObligations ≠ []) :
    report.accepted allowed = false := by
  simp [accepted, hunproved]

theorem accepted_prop_invariants_listed (report : TranspileReport) (allowed : List String)
    (h : report.accepted allowed = true) :
    ∀ name ∈ report.unenforcedPropInvariantTypes, name ∈ allowed :=
  (accepted_components report allowed h).2

end TranspileReport

/-! ## LCNF → Core → Ruby-AST composition -/

/-- The explicit, unproved frontend premise: every successful LCNF evaluation of a lowered call
is the Core value `evalCore` produces. This is the only semantic assumption about the frontend in
this file; the rest of the chain is `compileProg_sound`. -/
def LCNFRefinesCore (lcnfResult : Option Val) (coreResult : Except String Val) : Prop :=
  ∀ value, lcnfResult = some value → coreResult = .ok value

/-- Ruby-visible declaration names are unique. -/
def UniqueLoweredNames (prog : Prog) : Prop :=
  (prog.decls.map (·.name)).Nodup

/-- An accepted `TranspileReport` plus the explicit LCNF → Core premise gives the proved
Core → Ruby-AST correspondence for the same successful evaluation. The report's exported/helper
declaration inventory must be a permutation of the actual Core program declarations, and all
Ruby-visible Core declaration names are unique. The result keeps acceptance, inventory binding,
name uniqueness, and semantic correspondence as separate conjuncts; it does not by itself relate
LCNF values to Core values. -/
def ReportDescribesProgram (report : TranspileReport) (prog : Prog) : Prop :=
  report.programDecls = prog.decls.map (·.name)

theorem accepted_pipeline_unique_lowered_names
    (artifact : BoundTranspileArtifact) (allowedPropInvariants : List String)
    (haccept : artifact.report.accepted allowedPropInvariants = true) :
    UniqueLoweredNames artifact.program := by
  change (artifact.program.decls.map (·.name)).Nodup
  rw [← artifact.programDeclBinding]
  exact TranspileReport.accepted_program_declarations_unique artifact.report allowedPropInvariants haccept

theorem accepted_pipeline_success
    (artifact : BoundTranspileArtifact) (allowedPropInvariants : List String)
    (haccept : artifact.report.accepted allowedPropInvariants = true)
    (fuel : Nat) (fn : String) (args : List Expr) (lcnfResult : Option Val)
    (value : Val)
    (hrefines : LCNFRefinesCore lcnfResult
      (evalCore artifact.program (fuel + 1) [] (.call fn args)))
    (hlcnf : lcnfResult = some value) :
    artifact.report.accepted allowedPropInvariants = true ∧
      ReportDescribesProgram artifact.report artifact.program ∧
      UniqueLoweredNames artifact.program ∧
      evalRuby (compileProg artifact.program) (fuel + 1) [] (.send fn (compileExprList args)) =
        .ok (compileVal value) := by
  exact ⟨haccept, artifact.programDeclBinding,
    accepted_pipeline_unique_lowered_names artifact allowedPropInvariants haccept,
    compileProg_sound artifact.program fuel fn args value (hrefines value hlcnf)⟩

end LeanRuby.Frontend
