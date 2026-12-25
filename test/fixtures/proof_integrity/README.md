# Proof-integrity fixture (issue #53)

This is a neutral, non-customer fixture for a nontrivial full-equivalence
proof. It is not a production business claim.

- `Examples/NeutralBusiness.lean` defines an approved discount specification,
  a saturating-subtraction implementation, and the theorem
  `Examples.NeutralBusiness.specTotal_eq_implTotal`.
- `equivalence_claim.json` is the approved claim: formal specification,
  implementation AST declaration, evaluation semantics, observation scope
  (`all_inputs`), allowed input type, observations, assumptions, target commit,
  and the theorem source.
- `theorem_evidence.json` is produced by
  `ruby tools/extract_theorem_evidence.rb --theorems Examples.NeutralBusiness.specTotal_eq_implTotal`.
- `kernel_log.json` is produced by the real Lean elaborator through
  `ruby tools/check_equivalence_claim.rb`; it records the elaborated theorem
  type, expected proposition, definitional-equality result, axiom closure,
  target commit, and dependency digests.
- `proof_carrying.json` binds the claim, expected proposition, kernel log,
  extraction, implementation run, contract, toolchain, approval, and target
  commit.

Regenerate with:

```bash
ruby tools/generate_proof_integrity_fixture.rb
```

The positive test runs the checker live and reaches S5. Without a live replay
the same saved evidence is only S4. A changed specification or implementation,
a self-declared `True` proposition, a different theorem, a disallowed axiom, a
stale approval, or a forged/co-modified kernel log or extraction fails the
binding or the live kernel replay.
