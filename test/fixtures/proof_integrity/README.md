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

The positive test creates an ephemeral key in a temporary fixture, runs a
separate Minitest input, and checks actual Lean `implTotal` outputs for a
discount below, equal to, and above the gross total (`[5, 0, 0]`). The signed
run binds that test input and the Lean implementation file as dependencies;
the temporary public key is never added to the repository or accepted outside
the test's scoped trust-policy stub.

The checked-in `run.json` is a saved, self-declared record without a detached
trusted-runner attestation. Tests retain it as a negative fixture and require
the checker to reject it. Only the dynamically executed and temporarily signed
test record can support the positive S5 case. Without live kernel replay, that
signed test run can earn at most S4; the saved untrusted run never establishes
`run_verified` or S5. A changed specification or implementation,
a self-declared `True` proposition, a different theorem, a disallowed axiom, a
stale approval, or a forged/co-modified kernel log or extraction fails the
binding or the live kernel replay.
