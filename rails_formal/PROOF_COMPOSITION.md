# Bounded Proof Composition (#49)

This document is the human-readable companion to
`rails_formal/proof_composition.json`. The JSON manifest is the machine-readable
source of truth for the layer boundaries, theorem bindings, assumptions,
dependency judgement, same-specification attestation, and unsupported
constructs.

## What is proved

The limited leave-approval subset starts at the executable Level 2
`Effect.Program` and ends at the reduced safety property:

* `Rails.ProofComposition.createProgram_end_to_end_safety`
* `Rails.ProofComposition.approveProgram_end_to_end_safety`
* `Rails.ProofComposition.limitedSubset_trace_composition`

The composition conjoins the existing link theorems:

| Link | Theorem |
|---|---|
| Executable create program to finite concrete transition | `Rails.EffectBridge.railsCreateEffectProgram_refines_concreteSystem` |
| Executable approve program to finite concrete transition | `Rails.EffectBridge.railsApproveEffectProgram_refines_concreteSystem` |
| Concrete transition to Quint-shaped abstraction | `Rails.LeaveApprovalRefinement.railsConcreteRefinesQuint` |
| Abstract trace to closed transaction-safe effects | `Rails.ProofComposition.limitedSubset_trace_composition` |
| Executable create/approve programs end to end | `Rails.ProofComposition.createProgram_end_to_end_safety`, `Rails.ProofComposition.approveProgram_end_to_end_safety` |
| Lean Core AST to Ruby AST | `LeanRuby.CoreToRuby.compileProg_sound` |

The approved finite property is:

* owner `usedDays <= totalDays` after every admitted step; and
* every visible operation has an ordered, closed, transaction-safe effect
  trace; and
* a Quint-shaped abstract execution exists with the same visible labels.

It is **not** a whole-program Ruby, MRI, Rails, ActiveRecord, SQL, or Gem
equivalence claim.

## Proof origin and the real-Ruby boundary

The proof starts at `LeanRuby.Effect.Program` run under
`strictTransactionHandler`. The correspondence between that program and the
real Rails controller/ActiveRecord/SQLite execution is **tested replay plus an
explicit contract**, not a kernel theorem. The Core AST to Ruby AST step is
proved (`LeanRuby.CoreToRuby.compileProg_sound`); the printer, naming,
generated-artifact sync, runtime guards, and the real Rails call are tested or
contractual. The compiler-free differential path is never presented as proved.

## Theorem binding (R2)

Every theorem named by a link, property, proved assumption, or compiler-backed
verification path has an entry in `theorem_bindings`:

* `source` and `declaration_kind` (`theorem`/`lemma`, never an axiom/constant);
* the normalized actual `#check` statement and its SHA-256;
* the exact `#print axioms` closure (only `propext`, `Classical.choice`,
  `Quot.sound` are accepted; `sorryAx` and `Lean.ofReduceBool` are rejected);
* semantic conclusion markers that must occur in the statement;
* a nonempty input-domain description with at least one Lean-checked witness.

`ruby scripts/update_proof_composition_manifest.rb --write` refreshes the
statements, hashes, axioms, artifact pins, and same-spec digests by asking Lean.
`--check` fails if the manifest is stale.

## Assumption closure

Every open assumption names a boundary with the same kind:

* `caller_obligation` preconditions map to the `precondition` boundary;
* `tested` assumptions name an existing evidence artifact and the `tested`
  boundary;
* `contract`, `unverifiable`, and `fail_closed` assumptions map to the matching
  boundary kind.

A missing boundary, a kind mismatch, or a silently discharged contract is a
validation error. The report carries an `assumption_closure` section.

## Same specification through both paths (R1/R3)

`verify_same_specification!` no longer accepts status strings and path names.
It either re-executes both paths through a trusted runner (default) or verifies
an HMAC-signed execution attestation. Each path attestation binds:

* the spec content/file SHA-256, spec id, target property ids/theorems, and the
  full input-domain digest;
* the selected input ids and digest for that path (including preconditions);
* the implementation/generated artifact and harness paths and actual SHA-256;
* dependency versions, repository commit, command, start/finish time, exit
  status, measured-results SHA-256, and output SHA-256;
* a per-path run id and, in attestation mode, an HMAC-SHA256 signature.

A fabricated report without execution attestations is rejected. Different spec
content with the same id, a different input set, a different commit/artifact,
an unsigned or tampered attestation, a failed/unknown side, a reused run id, or
tampered results are negative tests. The old-commit counterexample and the
current rejection are recorded in
`rails_formal/evidence/issue49_r3_old_commit_counterexample.json`; regenerate
it with:

```sh
ruby scripts/issue49_old_commit_counterexample.rb --write
```

## Limited create/approve evidence (R4)

`rails_formal/create_approve_spec.json` runs the same finite create/approve
decision inputs through:

* `compiler_free`: `rails_formal/create_approve_reference.rb`; and
* `compiler_backed`: the Lean-authored policy core emitted as
  `rails_example/app/verified/paid_leave.rb`.

The real Lean check, both Ruby executions, same-spec re-execution, conditional
assumptions, and the real Rails replay attempt (recorded as unavailable when
the bundle is absent) are saved in
`rails_formal/evidence/create_approve_dual_path.json` by:

```sh
ruby scripts/write_create_approve_evidence.rb
```

## Dependencies (R5)

`dependencies` judges issues #7/#19/#21/#44/#53 individually. Any open or
unknown dependency must set `fail_closed: true`; it cannot widen the claim or
be promoted to `verified_bounded`. A resolved dependency needs pinned evidence.
The report exposes `dependencies.gate == "fail_closed"` and `open_ids`.

## Layer chain

1. **Evidence**: reduced-spec vectors, RSpec/Rails replay logs, and proof-audit
   output. Evidence is never promoted to a theorem.
2. **Common IR**: Level 2 `Effect.Program`, finite `ConcreteState`, and the
   Quint-shaped transition.
3. **Formal spec**: the reduced balance and trace-safety predicates.
4. **Verification**: Lean kernel build, axiom gate, theorem binding check,
   dual-path runner, and boundary validator.
5. **Compiler**: Ruby-to-effect-program importer and Lean-to-Ruby emitter edges.
   The Core-to-Ruby-AST step is proved; the parser, printer, naming, runtime
   guards, and artifact sync are tested.
6. **Implementation replay**: executable `Effect.Program` and the real Rails
   Action Pack / controller replay.
7. **Comprehension**: external and not measured.

## Commands

```sh
lake build --wfail
lake env lean test/verify_proofs.lean
ruby -w test/proof_composition_test.rb
ruby scripts/update_proof_composition_manifest.rb --check
ruby scripts/update_dual_path_spec_pins.rb --check
ruby tools/architecture.rb proof-composition \
  --spec test/fixtures/evaluation/bidirectional/authorization.json
```

`tools/architecture.rb proof-composition` exits non-zero for `broken` or
`incomplete` manifests and always prints the unsupported/unverifiable boundary
list. `bounded_with_contracts` is the expected status for this limited chain.

## Unsupported boundaries

* arbitrary Ruby dynamic dispatch, metaprogramming, and exceptions outside the
  imported subset;
* CRuby/MRI evaluation, native extensions, GC, and resource semantics outside
  the admitted model;
* Rails controllers, ActiveRecord callbacks/validations/associations outside
  the extracted fragment;
* PostgreSQL/MySQL/SQLite engine internals, isolation configuration, arbitrary
  SQL, and concurrent schedules;
* Gem and native FFI behavior outside the dependency contract registry;
* HTTP, wall-clock, background jobs, and out-of-transaction writes (fail
  closed);
* unresolved prerequisite issues #7/#19/#21/#44/#53;
* whole-program Ruby/Lean/Rails equivalence.
