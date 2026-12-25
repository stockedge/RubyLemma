# G-gate review packet: #21 / #30 / #31 / #34 / #35 / #49 / #54 / #60 / #62 / #63

Prepared on `agent/g-gates` and updated after the #34 wall-clock fall-through fix and
final G4 re-review (current main `81785e5`). Eight issues
(#21/#31/#34/#35/#49/#54/#60/#63) passed the independent G4 review and are
resolved; #30/#62 were rejected and keep G4 `not_run`. This evidence update performed no GitHub close, reopen, or push.

## Scope and method

- The W1 contracts in `criterion_contracts.json` keep the exact current GitHub
  propositions. G1/G2/G3/G5 contracts were filled with the command, input, and
  artifact digest; no criterion text was changed.
- G1 uses `tools/assurance_gate_matrix.rb` and `test/g_gate_matrix_test.rb` to
  project every condition to the exact contract digest and resolution evidence
  (commit, test, command, input/dependency/artifact digests, measured Minitest
  result, and observed tool versions). The matrix explicitly records `not_run`
  gaps instead of substituting a total count or a bare hash.
- G2 uses `test/g_gate_old_commit_repro_test.rb`. Each old defect is reproduced
  in a detached worktree at `2a7f3fa8` or `a539f5e`; old non-termination is
  detected with an external timeout. The current regression is then run on the
  same neutral fixture. The named mutation regression is also run.
- G3 uses a clean detached worktree at the integration commit. Issue-specific
  tests, real CBMC/Kani, Z3, Quint/Veil, Lean, Rails/PostgreSQL, and the G1
  evidence verifier were re-run. A skip/timeout/unknown was not counted as a
  pass.
- G5 refreshes the all-pages GitHub snapshot (17 PRs excluded), synchronizes
  the catalog/contracts/resolution/audit, and runs the synchronization gate.
  The live 2026-12-12 reopen of #13/#22/#27/#32/#33/#39/#41 was added as
  `not_run`, so those seven issues were withdrawn from `resolved`.
- G4 is tested for #21/#31/#34/#35/#49/#54/#60/#63 with the independent review
  documents (`g4_review.json` and `g4_review_34.json`) plus the test witnesses.
  #30/#62 keep G4 `not_run`.

## Shared evidence

| Gate | Test / command | Artifact | Measured result |
| --- | --- | --- | --- |
| G1 | `C:/Ruby34-x64/bin/ruby.exe -w test/g_gate_matrix_test.rb` | `rails_formal/assurance/runs/local/g_gate_matrix.json` | 10 runs, 2729 assertions, 0 failures, 0 errors, 0 skips |
| G2 | `C:/Ruby34-x64/bin/ruby.exe -w test/g_gate_old_commit_repro_test.rb` | `rails_formal/assurance/runs/local/g_gate_old_commit_repro.json` | 10 runs, 130 assertions, 0 failures, 0 errors, 0 skips |
| G3 verifier | same G1 test in the clean worktree | `rails_formal/assurance/runs/clean/g_gate_matrix.json` | 10 runs, 2729 assertions, 0 failures, 0 errors, 0 skips |
| G4 witness | `C:/Ruby34-x64/bin/ruby.exe -w test/g4_review_test.rb` | `rails_formal/assurance/runs/local/g4_review.json` | 1 run, 620 assertions, 0 failures, 0 errors, 0 skips |
| G5 | `C:/Ruby34-x64/bin/ruby.exe -w test/g_gate_sync_test.rb` | `rails_formal/assurance/runs/local/g_gate_sync.json` | 5 runs, 528 assertions, 0 failures, 0 errors, 0 skips |

The run records are signed by `local-windows-ed25519-20261210` in
`rails_formal/assurance/attestations/`. The G1/G3 matrix is in
`rails_formal/assurance/g_gate_matrix.json` (10 issues, 140 criteria).

Tool versions bound by the matrix: Ruby 3.4.13, Lean 4.36.0, Z3 4.13.0,
Quint 0.35.0 (Veil backend), Kani 0.68.0, CBMC 6.11.0.

## C-criteria and #30.G3 evidence

| Contract | Run artifact | Command | Measured result |
| --- | --- | --- | --- |
| 54.C1-C4 | `runs/clean/pbt_strengthened.json` | `C:/Ruby34-x64/bin/ruby.exe -w test/pbt_strengthened_test.rb` | 31 runs, 510 assertions, 0 skips |
| 60.C1-C2 | `runs/local/dependency_registry.json` | `ruby -w test/dependency_registry_test.rb` | 48 runs, 416 assertions, 0 skips |
| 60.C3-C4 | `runs/local/dependency_registry.json`, `runs/clean/native_evidence_reexecution.json` | `ruby -w test/dependency_registry_test.rb`; `C:/Ruby34-x64/bin/ruby.exe -w test/native_evidence_reexecution_test.rb` | 48 runs / 2 runs, 0 skips |
| 62.C1-C4 | `runs/clean/evaluation_matrix_r1_r5.json` | `C:/Ruby34-x64/bin/ruby.exe -w test/evaluation_matrix_r1_r5_test.rb` | 9 runs, 100 assertions, 0 skips |
| 63.C1-C4 | `runs/clean/pbt_strengthened.json`, `runs/local/pbt_exception_swap.json` | `C:/Ruby34-x64/bin/ruby.exe -w test/pbt_strengthened_test.rb`; `C:/Ruby34-x64/bin/ruby.exe -w test/pbt_exception_swap_test.rb` | 30 runs / 1 run, 20 assertions, 0 skips |
| 30.G3 | `runs/clean/hoare_obligations.json`, `runs/clean/semantic_diff.json`, `runs/clean/g_gate_matrix.json` | `C:/Ruby34-x64/bin/ruby.exe -w test/hoare_obligations_r1_r5_test.rb`; `C:/Ruby34-x64/bin/ruby.exe -w test/semantic_diff_test.rb`; `C:/Ruby34-x64/bin/ruby.exe -w test/g_gate_matrix_test.rb` | 12/42/10 runs, 0 skips |

The #63 exception-swap artifact is a dedicated neutral fixture: the original
failure is `RuntimeError`; a candidate that raises `ArgumentError` is counted
as a signature rejection and never replaces the minimized counterexample.

## Per-issue status

Legend: `T` = tested, `N` = not_run. The G1/G2/G5 evidence is shared; the table
lists the issue-specific G3 evidence and every remaining gap.

| Issue | C1-C4 | R1-R5 | G1 | G2 | G3 | G4 | G5 | G3 evidence / unresolved gap |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| #21 | T | T | T | T | T | T | T | `clean/dependency_registry.json`, `clean/native_evidence_reexecution.json`; real WSL Kani/CBMC re-execution, 0 skips; G4 verified |
| #30 | T | T | T | T | T | N | T | `clean/hoare_obligations.json`, `clean/semantic_diff.json`, `clean/g_gate_matrix.json`; real Z3, 0 skips. G4 rejected (R2/G1/G3/G4); hosted CI billing remains a separate limitation. |
| #31 | T | T | T | T | T | T | T | `clean/updr_veil.json` (real Veil/Quint), `clean/updr_preservation.json`; 0 skips; G4 verified |
| #34 | T | T | T | T | T | T | T | `clean/pbt_strengthened.json`, `clean/verification_portfolio.json`; G1/G3 rebound after the wall-clock fix; G4 re-review verified with `g4_review_34.json`; resolved/closed |
| #35 | T | T | T | T | T | T | T | `clean/stateful_harness.json`, `clean/replay_quint_trace.json`; real Rails/PostgreSQL/Quint, 0 skips; G4 verified |
| #49 | T | T | T | T | T | T | T | `clean/proof_composition.json`; real Lean/Rails/PostgreSQL, 19 runs, 0 skips; G4 verified |
| #54 | T | T | T | T | T | T | T | `clean/pbt_strengthened.json`; C1-C4 bound to the full 30-test PBT suite; G4 verified |
| #60 | T | T | T | T | T | T | T | `local/dependency_registry.json`, `clean/native_evidence_reexecution.json`; C1-C4 bound; G4 verified |
| #62 | T | T | T | T | T | N | T | `clean/evaluation_matrix_r1_r5.json`; C1-C4 bound. C4 uses the neutral strict fixture, not OSS #47 data; G4 rejected (C4/R1/R4/R5/G4). |
| #63 | T | T | T | T | T | T | T | `clean/pbt_strengthened.json` plus `local/pbt_exception_swap.json`; C1-C4 bound; G4 verified |

## Exact G2 counterexamples and expected/actual

| Issue | Old commit / fixture | Old actual | Current expected / actual |
| --- | --- | --- | --- |
| #21, #60 | `2a7f3fa8` `test_executed_native_evidence_with_a_valid_tool_run_can_reach_s4`; synthetic fixture with self-declared `executed` | Old test passes and claims S4 | Current `test_self_declared_executed_flags_without_signed_attestation_cannot_reach_s4` passes; full dependency-registry suite 48/48 |
| #30 | `2a7f3fa8` `reachable_states` on `counterexample_a`/`b`/`c` | A adds false `x=1`; B does not terminate; C marks a non-executable postcondition `passed` | Current Hoare suite 12/12 with Z3; A/C reachable `{x=0}`, B reports `out_of_domain_update` |
| #31 | `2a7f3fa8` `ReducedModelPreservation.audit` with identity mapping and full `x:0->1`, reduced `x:0->0` | `preserved` | Current preservation suite 16/16; `not_preserved` + `simulation_failure` |
| #34, #63 | `2a7f3fa8` shrinker with `min=-1,max=1` | 0 ↔ -1 cycle, external 8 s timeout | Current zero/minus-one regression terminates; measure mutation killed |
| #35 | `2a7f3fa8` `StatefulHarness.shrink` with final replay agreeing | `reduced` and a regression artifact | Current regression returns `non_reproducible`; final-signature mutation killed |
| #49 | `2a7f3fa8` fake dual report without execution evidence | `same_spec_verified` | `scripts/issue49_old_commit_counterexample.rb` reports `rejected_by_regression`; mutation test passes |
| #54 | `a539f5e` all-rejected pre/post and `2a7f3fa8` rare `x == 543210` PRE | All-rejected `status=passed`, `tested=0`; rare PRE `unsatisfiable_preconditions` | Current rare-PRE and zero-tested mutation regressions pass; diagnosis is `no_valid_sample_found` |
| #60 | `a539f5e` `assurance_cap("pure_return_only","proved",{"status":"proved","issues":[...]})` | `S4` despite native issues | Current native-evidence negatives reject the same promotion |
| #62 | `a539f5e` `EvaluationMatrix.evaluate` with `unknown`/`failed` methods and invented defects | `valid`, defects counted | Current evaluation-matrix suite 9/9; unknown/failed/empty methods do not count |
| #63 | `a539f5e` min=10/max=20 shrink | Final `n=0` outside the generator domain with the original `result` | Current domain-preserving shrink regression passes |

## G3 clean checkout

- Commit used for the rebind clean runs: `1c346a8` (detached worktree
  `g-gates-g4`); earlier clean runs remain at `56af99e`/`be9c888`.
- The G3 artifacts are under `rails_formal/assurance/runs/clean/`.
- Commands and measured results are in each artifact's `command` and
  `structured_result`; all bound G3 artifacts report 0 failures/errors/skips.
- #30.G3 is bound to `clean/hoare_obligations.json` (real Z3),
  `clean/semantic_diff.json` (real Z3), and `clean/g_gate_matrix.json`
  (evidence verification). Hosted CI billing remains a separate limitation,
  but the clean-checkout replay required by G3 is bound.
- #34.G1/G3 were re-run after the wall-clock fall-through fix: the clean
  `pbt_strengthened` (31 runs, 510 assertions) and `verification_portfolio`
  (44 runs, 470 assertions) artifacts are bound. The final G4 re-review verified
  #34 with `g4_review_34.json` and the `g4_review_34_test.rb` witness.
- The G3 verifier (`clean/g_gate_matrix.json`) re-validated the final ledger,
  including the G1/G2/G3/G4/G5 evidence bindings.

## G4 independent review

- Reviewer: `independent-g4-reviewer` (worktree `agent-g4-review`, base
  `815172e`). The review document is `rails_formal/assurance/g4_review.json`;
  its test witness is `runs/local/g4_review.json` (1 run, 620 assertions,
  0 skips).
- Verified: #21, #31, #34, #35, #49, #54, #60, #63. #34's final review is in
  `g4_review_34.json` with the `test/g4_review_34_test.rb` witness. They are
  `resolved`.
- Rejected: #30 (R2/G1/G3/G4) and #62 (C4/R1/R4/R5/G4). Their G4 stays
  `not_run`, and their exact blockers are in the G4 review artifacts.

## G5 synchronization and live reopens

- Snapshot: `rails_formal/assurance/github_issue_state.json`, captured
  `2026-12-12T14:43:30Z`, 1 page, 67 issue records, 17 PRs excluded, complete.
- `ruby tools/assurance_sync.rb check` reports all 67 records agree with the
  catalog and 645 criteria.
- The live snapshot added 10 R/G conditions each to #13/#22/#27/#32/#33/#39/#41.
  They were added to the catalog/contracts/resolution/audit as `not_run`; those
  seven issues moved from `resolved` to `partially_resolved`.
- Close eligibility: 0 eligible, 0 close-allowed in the offline snapshot. The
  eight G4-verified issues are resolved; #30/#62 remain blocked by their
  `not_run` G4 and rejected criteria. No GitHub write was performed.

## Unresolved gaps for the independent reviewer

1. **G4 is `not_run` for #30/#62.** #30 rejected R2/G1/G3/G4; #62 rejected
   C4/R1/R4/R5/G4. The other eight G4 reviews are verified, including #34's
   final post-fix review.
2. **#62.C4 uses the neutral strict fixture, not OSS production data.** The
   real Ruby/Z3/Lean execution and independent aggregate oracle are bound, but
   #47's OSS/holdout evaluation remains separately open. The C4 boundary is
   recorded in the evidence item; no production-data claim is made.
3. **#21/#60 native certificates are external trust.** Kani/CBMC were really
   re-executed, but the Lean kernel does not replay those certificates; the
   signed attestation is the trust boundary.
4. **G1's own artifact is a fixed point.** The matrix test validates every other
   condition and the G1/G2/G3/G5 evidence entries; the G3 clean verifier
   re-validates the final ledger. No criterion is marked proved from a bare
   hash or a self-declared status.
5. **#30's hosted CI billing limitation remains.** G3's clean-checkout replay is
   bound; a hosted CI execution is not claimed.

## Reproduction commands

```powershell
# G1 matrix
ruby -w test/g_gate_matrix_test.rb
ruby tools/assurance_gate_matrix.rb verify

# G2 old-commit counterexamples
ruby -w test/g_gate_old_commit_repro_test.rb

# G4 independent review witness
ruby -w test/g4_review_test.rb

# G5 live synchronization (network refresh, no GitHub write)
ruby tools/assurance_sync.rb refresh
ruby tools/assurance_sync.rb check
ruby -w test/g_gate_sync_test.rb

# Full gate
ruby tools/assurance.rb check
```

