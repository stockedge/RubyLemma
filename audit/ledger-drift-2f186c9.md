# Evidence changes at 2f186c9

GitHub was checked at 2026-12-14 04:47 UTC. All 143 issue revisions, body hashes and states matched the [archived snapshot](github-issues-2026-12-13.json).
The review import found changed or missing files in 61 historical decisions, including all 24 closed issues.
The affected bindings cover 409 criteria, including 160 of the 175 closed-issue criteria.
The other 15 still need individual review. See the [local replay index](CLOSED_REPLAYS.md).
The 514 proposed contracts for newly tracked criteria remain unapproved.

To reproduce the file comparison at commit `2f186c9`, run
`ruby tools/assurance_import.rb audit/github-issues-2026-12-13.json .lake/review-2f186c9`
and inspect `superseded_decisions.json` in that new directory.
Each record carries the original evidence index and both hashes. The tables below group paths by the exact set of affected criterion IDs per issue.
An unbound path can invalidate the issue decision even though no criterion cites it directly.
No prior decision or contract was updated by this comparison.

## Closed issues with changed evidence

### [#2](https://github.com/stockedge/lean-ruby-transpiler/issues/2) (2/3 affected)

| Criteria | Changed or missing paths |
|---|---|
| 2.C1, 2.C3 | `.github/workflows/lean_action_ci.yml`<br>`test/toolchain_compatibility_test.rb`<br>`tools/toolchain_compatibility.json` |

### [#4](https://github.com/stockedge/lean-ruby-transpiler/issues/4) (3/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 4.C1, 4.C2, 4.C3 | `.github/workflows/lean_action_ci.yml`<br>`test/toolchain_compatibility_test.rb`<br>`tools/toolchain_compatibility.json` |

### [#6](https://github.com/stockedge/lean-ruby-transpiler/issues/6) (1/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 6.C4 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_backends.rb`<br>`lib/rails_formal/policy_expression_lean.rb`<br>`lib/rails_formal/policy_expression_lean_semantics.rb`<br>`lib/rails_formal/policy_expression_typing.rb`<br>`test/policy_expression_backends_test.rb`<br>`test/policy_expression_lean_semantics_test.rb` |

### [#8](https://github.com/stockedge/lean-ruby-transpiler/issues/8) (2/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 8.C2, 8.C4 | `test/import_ruby_test.rb` |

### [#9](https://github.com/stockedge/lean-ruby-transpiler/issues/9) (2/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 9.C2, 9.C4 | `lib/rails_formal/frontend_emitter_validation.rb`<br>`test/frontend_emitter_validation_test.rb` |

### [#11](https://github.com/stockedge/lean-ruby-transpiler/issues/11) (4/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 11.C1, 11.C2, 11.C4 | `test/rubycore_feature_inventory_test.rb` |
| 11.C1, 11.C2, 11.C3, 11.C4 | `lib/rails_formal/rubycore_feature_inventory.rb`<br>`rails_formal/assurance/rubycore_feature_inventory.json` |

### [#12](https://github.com/stockedge/lean-ruby-transpiler/issues/12) (4/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 12.C1, 12.C2, 12.C3, 12.C4 | `Rails/RSpecMatcherSemantics.lean` |

### [#14](https://github.com/stockedge/lean-ruby-transpiler/issues/14) (4/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 14.C1, 14.C2, 14.C3, 14.C4 | `lib/rails_formal/evidence.rb`<br>`lib/rails_formal/semantic_preservation.rb`<br>`rails_example/test/observation_probe.rb`<br>`test/rails_formal_test.rb` |

### [#15](https://github.com/stockedge/lean-ruby-transpiler/issues/15) (1/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 15.C4 | `lib/rails_formal/evidence.rb`<br>`lib/rails_formal/semantic_preservation.rb`<br>`test/rails_formal_test.rb` |

### [#16](https://github.com/stockedge/lean-ruby-transpiler/issues/16) (3/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 16.C1, 16.C3, 16.C4 | `lib/rails_formal/evidence.rb`<br>`lib/rails_formal/semantic_preservation.rb`<br>`rails_example/test/postgres_active_record_differential.rb`<br>`rails_example/test/postgres_sql_differential.rb`<br>`test/fixtures/contracts/rails_sql_differential.json`<br>`test/rails_formal_test.rb` |

### [#18](https://github.com/stockedge/lean-ruby-transpiler/issues/18) (3/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 18.C1, 18.C3, 18.C4 | `lib/rails_formal/evidence.rb`<br>`lib/rails_formal/semantic_preservation.rb`<br>`rails_example/test/postgres_concurrency_probe.rb`<br>`test/rails_formal_test.rb` |

### [#19](https://github.com/stockedge/lean-ruby-transpiler/issues/19) (3/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 19.C2, 19.C3 | `rails_example/formal/refinement.json` |
| 19.C2 | `Rails/ConcurrencyIsolation.lean`<br>`tools/check_refinement_contract.rb` |
| 19.C2, 19.C4 | `Rails/EffectBridge.lean` |

### [#20](https://github.com/stockedge/lean-ruby-transpiler/issues/20) (4/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 20.C1, 20.C2, 20.C3, 20.C4 | `lib/rails_formal/dependency_registry.rb`<br>`lib/rails_formal/native_contract.rb`<br>`test/dependency_registry_test.rb` |

### [#21](https://github.com/stockedge/lean-ruby-transpiler/issues/21) (14/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 21.C1, 21.C2, 21.C3, 21.C4, 21.G2, 21.G3, 21.R1, 21.R2, 21.R3, 21.R4, 21.R5 | `test/dependency_registry_test.rb` |
| 21.C1, 21.C2, 21.C3, 21.C4, 21.G3, 21.R1, 21.R2, 21.R3, 21.R4, 21.R5 | `lib/rails_formal/dependency_registry.rb`<br>`lib/rails_formal/native_contract.rb` |
| 21.G2, 21.G3, 21.R1, 21.R2, 21.R4, 21.R5 | `test/native_evidence_reexecution_test.rb` |
| 21.G1, 21.G3, 21.G5 | `lib/rails_formal/assurance.rb`<br>`lib/rails_formal/proof_carrying.rb` |
| 21.G2 | `lakefile.toml`<br>`test/g_gate_old_commit_repro_test.rb`<br>`test/pbt_strengthened_test.rb`<br>`test/proof_composition_test.rb`<br>`test/stateful_harness_test.rb`<br>`test/updr_preservation_test.rb` |
| 21.G5 | `lib/rails_formal/assurance_ledger.rb`<br>`lib/rails_formal/assurance_sync.rb` |
| 21.G4 | `rails_formal/assurance/g4_review.json` |

### [#23](https://github.com/stockedge/lean-ruby-transpiler/issues/23) (4/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 23.C2, 23.C3, 23.C4 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb` |
| 23.C1, 23.C2, 23.C3, 23.C4 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb` |
| 23.C1, 23.C3 | `test/policy_expression_synthesizer_test.rb` |
| 23.C4 | `test/policy_synthesis_comparison_test.rb` |

### [#24](https://github.com/stockedge/lean-ruby-transpiler/issues/24) (4/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 24.C1, 24.C2, 24.C3, 24.C4 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/policy_witness_concretizer.rb`<br>`test/policy_witness_concretizer_rails_test.rb` |

### [#25](https://github.com/stockedge/lean-ruby-transpiler/issues/25) (4/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 25.C1, 25.C2, 25.C3, 25.C4 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_intervention_analysis.rb` |

### [#31](https://github.com/stockedge/lean-ruby-transpiler/issues/31) (14/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 31.C1, 31.C2, 31.C3, 31.C4, 31.G3, 31.R4, 31.R5 | `lib/rails_formal/verification_portfolio.rb`<br>`test/updr_veil_test.rb` |
| 31.C1, 31.C2, 31.C3, 31.C4, 31.G3, 31.R1, 31.R2, 31.R3, 31.R4, 31.R5 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/semantic_diff.rb` |
| 31.C1, 31.C2, 31.C3, 31.C4, 31.G1, 31.G3, 31.G5, 31.R1, 31.R2, 31.R3, 31.R4, 31.R5 | `lib/rails_formal/proof_carrying.rb` |
| 31.G2, 31.G3, 31.R1, 31.R2, 31.R3, 31.R4, 31.R5 | `test/updr_preservation_test.rb` |
| 31.G1, 31.G3, 31.G5 | `lib/rails_formal/assurance.rb` |
| 31.G2 | `lakefile.toml`<br>`test/dependency_registry_test.rb`<br>`test/g_gate_old_commit_repro_test.rb`<br>`test/native_evidence_reexecution_test.rb`<br>`test/pbt_strengthened_test.rb`<br>`test/proof_composition_test.rb`<br>`test/stateful_harness_test.rb` |
| 31.G5 | `lib/rails_formal/assurance_ledger.rb`<br>`lib/rails_formal/assurance_sync.rb` |
| 31.G4 | `rails_formal/assurance/g4_review.json` |

### [#34](https://github.com/stockedge/lean-ruby-transpiler/issues/34) (14/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 34.C1, 34.C2, 34.C3, 34.C4 | `rails_formal/assurance/runs/local/verification_portfolio.json` |
| 34.C1, 34.C2, 34.C3, 34.C4, 34.G3, 34.R1, 34.R2, 34.R3, 34.R4, 34.R5 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/semantic_diff.rb`<br>`lib/rails_formal/verification_portfolio.rb` |
| 34.C1, 34.C2, 34.C3, 34.C4, 34.G1, 34.G3, 34.G5, 34.R1, 34.R2, 34.R3, 34.R4, 34.R5 | `lib/rails_formal/proof_carrying.rb` |
| 34.G2, 34.G3, 34.R1, 34.R2, 34.R3, 34.R4, 34.R5 | `test/pbt_strengthened_test.rb` |
| 34.G1, 34.G3, 34.G5 | `lib/rails_formal/assurance.rb` |
| 34.G2 | `lakefile.toml`<br>`test/dependency_registry_test.rb`<br>`test/g_gate_old_commit_repro_test.rb`<br>`test/native_evidence_reexecution_test.rb`<br>`test/proof_composition_test.rb`<br>`test/stateful_harness_test.rb`<br>`test/updr_preservation_test.rb` |
| 34.G3 | `rails_formal/assurance/runs/clean/verification_portfolio.json` |
| 34.G5 | `lib/rails_formal/assurance_ledger.rb`<br>`lib/rails_formal/assurance_sync.rb` |
| 34.G4 | `rails_formal/assurance/g4_review_34.json` |

### [#35](https://github.com/stockedge/lean-ruby-transpiler/issues/35) (14/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 35.C1, 35.C3, 35.C4, 35.G2, 35.G3, 35.R1, 35.R2, 35.R3, 35.R4 | `test/stateful_harness_test.rb` |
| 35.C1, 35.C3, 35.C4, 35.G3, 35.R1, 35.R2, 35.R3, 35.R4 | `lib/rails_formal/stateful_harness.rb` |
| 35.C2, 35.G3, 35.R1, 35.R2, 35.R3, 35.R5 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/semantic_diff.rb`<br>`test/replay_quint_trace_test.rb` |
| 35.C2, 35.R1, 35.R2, 35.R3, 35.R5 | `rails_example/test/run_stateful_pbt.rb`<br>`rails_example/test/run_stateful_sequence.rb` |
| 35.C2, 35.G1, 35.G3, 35.G5, 35.R1, 35.R2, 35.R3, 35.R5 | `lib/rails_formal/proof_carrying.rb` |
| 35.G1, 35.G3, 35.G5 | `lib/rails_formal/assurance.rb` |
| 35.G2 | `lakefile.toml`<br>`test/dependency_registry_test.rb`<br>`test/g_gate_old_commit_repro_test.rb`<br>`test/native_evidence_reexecution_test.rb`<br>`test/pbt_strengthened_test.rb`<br>`test/proof_composition_test.rb`<br>`test/updr_preservation_test.rb` |
| 35.G3 | `rails_formal/assurance/runs/clean/replay_quint_trace.json`<br>`rails_formal/assurance/runs/clean/stateful_harness.json` |
| 35.G5 | `lib/rails_formal/assurance_ledger.rb`<br>`lib/rails_formal/assurance_sync.rb` |
| 35.G4 | `rails_formal/assurance/g4_review.json` |

### [#49](https://github.com/stockedge/lean-ruby-transpiler/issues/49) (14/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 49.C1, 49.C2, 49.C3, 49.C4, 49.G2, 49.G3, 49.R1, 49.R2, 49.R3, 49.R4, 49.R5 | `test/proof_composition_test.rb` |
| 49.C1, 49.C2, 49.C3, 49.C4, 49.R1, 49.R2, 49.R3, 49.R4, 49.R5 | `rails_formal/proof_composition.json`<br>`test/verify_proofs.lean` |
| 49.C1, 49.C2, 49.C3, 49.C4, 49.G3, 49.R1, 49.R2, 49.R3, 49.R4, 49.R5 | `lib/rails_formal/architecture.rb`<br>`lib/rails_formal/proof_composition.rb` |
| 49.G1, 49.G3, 49.G5 | `lib/rails_formal/assurance.rb`<br>`lib/rails_formal/proof_carrying.rb` |
| 49.G2 | `lakefile.toml`<br>`test/dependency_registry_test.rb`<br>`test/g_gate_old_commit_repro_test.rb`<br>`test/native_evidence_reexecution_test.rb`<br>`test/pbt_strengthened_test.rb`<br>`test/stateful_harness_test.rb`<br>`test/updr_preservation_test.rb` |
| 49.G3 | `rails_formal/assurance/runs/clean/proof_composition.json` |
| 49.G5 | `lib/rails_formal/assurance_ledger.rb`<br>`lib/rails_formal/assurance_sync.rb` |
| 49.G4 | `rails_formal/assurance/g4_review.json` |

### [#54](https://github.com/stockedge/lean-ruby-transpiler/issues/54) (14/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| Unbound | `rails_formal/assurance/sync_gate.md` |
| 54.C1, 54.C2, 54.C3, 54.C4, 54.G2, 54.G3, 54.R1, 54.R2, 54.R3, 54.R4, 54.R5 | `test/pbt_strengthened_test.rb` |
| 54.C1, 54.C2, 54.C3, 54.C4, 54.G3, 54.R1, 54.R2, 54.R3, 54.R4, 54.R5 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/semantic_diff.rb`<br>`lib/rails_formal/verification_portfolio.rb` |
| 54.C1, 54.C2, 54.C3, 54.C4, 54.G1, 54.G3, 54.G5, 54.R1, 54.R2, 54.R3, 54.R4, 54.R5 | `lib/rails_formal/proof_carrying.rb` |
| 54.R3, 54.R5 | `rails_formal/assurance/runs/local/verification_portfolio.json` |
| 54.G1, 54.G3, 54.G5 | `lib/rails_formal/assurance.rb` |
| 54.G2 | `lakefile.toml`<br>`test/dependency_registry_test.rb`<br>`test/g_gate_old_commit_repro_test.rb`<br>`test/native_evidence_reexecution_test.rb`<br>`test/proof_composition_test.rb`<br>`test/stateful_harness_test.rb`<br>`test/updr_preservation_test.rb` |
| 54.G3 | `rails_formal/assurance/runs/clean/verification_portfolio.json` |
| 54.G5 | `lib/rails_formal/assurance_ledger.rb`<br>`lib/rails_formal/assurance_sync.rb` |
| 54.G4 | `rails_formal/assurance/g4_review.json` |

### [#60](https://github.com/stockedge/lean-ruby-transpiler/issues/60) (14/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| Unbound | `rails_formal/assurance/sync_gate.md` |
| 60.C1, 60.C2, 60.C3, 60.C4, 60.G2, 60.G3, 60.R1, 60.R2, 60.R3, 60.R4, 60.R5 | `test/dependency_registry_test.rb` |
| 60.C1, 60.C2, 60.C3, 60.C4, 60.G3, 60.R1, 60.R2, 60.R3, 60.R4, 60.R5 | `lib/rails_formal/dependency_registry.rb`<br>`lib/rails_formal/native_contract.rb` |
| 60.C3, 60.C4, 60.G2, 60.G3, 60.R2, 60.R4 | `test/native_evidence_reexecution_test.rb` |
| 60.G1, 60.G3, 60.G5 | `lib/rails_formal/assurance.rb`<br>`lib/rails_formal/proof_carrying.rb` |
| 60.G2 | `lakefile.toml`<br>`test/g_gate_old_commit_repro_test.rb`<br>`test/pbt_strengthened_test.rb`<br>`test/proof_composition_test.rb`<br>`test/stateful_harness_test.rb`<br>`test/updr_preservation_test.rb` |
| 60.G5 | `lib/rails_formal/assurance_ledger.rb`<br>`lib/rails_formal/assurance_sync.rb` |
| 60.G4 | `rails_formal/assurance/g4_review.json` |

### [#63](https://github.com/stockedge/lean-ruby-transpiler/issues/63) (14/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| Unbound | `rails_formal/assurance/sync_gate.md` |
| 63.C1, 63.C2, 63.C3, 63.C4, 63.G2, 63.G3, 63.R1, 63.R2, 63.R3, 63.R4 | `test/pbt_strengthened_test.rb` |
| 63.C1, 63.C2, 63.C3, 63.C4, 63.G3, 63.R1, 63.R2, 63.R3, 63.R4 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/verification_portfolio.rb` |
| 63.C1, 63.C2, 63.C3, 63.C4, 63.G3, 63.R1, 63.R2, 63.R3, 63.R4, 63.R5 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/semantic_diff.rb` |
| 63.C1, 63.C2, 63.C3, 63.C4, 63.G1, 63.G3, 63.G5, 63.R1, 63.R2, 63.R3, 63.R4, 63.R5 | `lib/rails_formal/proof_carrying.rb` |
| 63.R5 | `rails_example/test/run_stateful_pbt.rb`<br>`rails_example/test/run_stateful_sequence.rb`<br>`test/replay_quint_trace_test.rb` |
| 63.G1, 63.G3, 63.G5 | `lib/rails_formal/assurance.rb` |
| 63.G2 | `lakefile.toml`<br>`test/dependency_registry_test.rb`<br>`test/g_gate_old_commit_repro_test.rb`<br>`test/native_evidence_reexecution_test.rb`<br>`test/proof_composition_test.rb`<br>`test/updr_preservation_test.rb` |
| 63.G2, 63.G3 | `test/stateful_harness_test.rb` |
| 63.G3 | `lib/rails_formal/stateful_harness.rb`<br>`rails_formal/assurance/runs/clean/stateful_harness.json`<br>`rails_formal/assurance/runs/clean/verification_portfolio.json` |
| 63.G5 | `lib/rails_formal/assurance_ledger.rb`<br>`lib/rails_formal/assurance_sync.rb` |
| 63.C3 | `test/pbt_exception_swap_test.rb` |
| 63.G4 | `rails_formal/assurance/g4_review.json` |

## Open issues with changed evidence

### [#1](https://github.com/stockedge/lean-ruby-transpiler/issues/1) (3/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 1.C1, 1.C2, 1.C3 | `scripts/audit_proofs.sh`<br>`test/verify_proofs.lean` |
| 1.C1, 1.C2 | `ML50.lean`<br>`lakefile.toml`<br>`ml50/Core.lean`<br>`ml50/Proofs.lean` |
| 1.C2, 1.C3 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_lean.rb`<br>`lib/rails_formal/policy_expression_lean_semantics.rb`<br>`lib/rails_formal/policy_expression_typing.rb` |

### [#3](https://github.com/stockedge/lean-ruby-transpiler/issues/3) (1/12 affected)

| Criteria | Changed or missing paths |
|---|---|
| 3.C2 | `scripts/verify_ruby_lean_snapshot.py`<br>`test/test_ruby_lean_snapshot.py` |

### [#5](https://github.com/stockedge/lean-ruby-transpiler/issues/5) (0/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| Unbound | `.github/workflows/lean_action_ci.yml` |

### [#7](https://github.com/stockedge/lean-ruby-transpiler/issues/7) (9/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 7.C3, 7.C4, 7.R5 | `lib/rails_formal/policy_expression_lean_semantics.rb`<br>`test/policy_expression_backends_test.rb` |
| 7.C3, 7.C4, 7.G2, 7.R1, 7.R2, 7.R3, 7.R4, 7.R5 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_backends.rb`<br>`lib/rails_formal/policy_expression_typing.rb` |
| 7.C4 | `.github/workflows/lean_action_ci.yml` |
| 7.S1 | `lib/rails_formal/assurance_sync.rb`<br>`test/assurance_sync_test.rb` |

### [#10](https://github.com/stockedge/lean-ruby-transpiler/issues/10) (9/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 10.C3, 10.C4, 10.G2, 10.R1, 10.R2, 10.R3, 10.R4, 10.R5 | `lib/rails_formal/frontend_emitter_validation.rb`<br>`test/frontend_emitter_validation_test.rb` |
| 10.S1 | `lib/rails_formal/assurance_sync.rb`<br>`test/assurance_sync_test.rb` |

### [#13](https://github.com/stockedge/lean-ruby-transpiler/issues/13) (4/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 13.C1, 13.C2, 13.C3, 13.C4 | `lib/rails_formal/evidence.rb`<br>`lib/rails_formal/evidence_audit.rb`<br>`lib/rails_formal/semantic_preservation.rb`<br>`test/evidence_audit_test.rb` |

### [#17](https://github.com/stockedge/lean-ruby-transpiler/issues/17) (3/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 17.C2, 17.C3, 17.C4 | `lib/rails_formal/evidence.rb`<br>`lib/rails_formal/semantic_preservation.rb`<br>`test/rails_formal_test.rb` |

### [#22](https://github.com/stockedge/lean-ruby-transpiler/issues/22) (4/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 22.C1, 22.C2, 22.C3, 22.C4 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb` |

### [#26](https://github.com/stockedge/lean-ruby-transpiler/issues/26) (10/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 26.C1, 26.C2, 26.C3, 26.C4, 26.G2, 26.R1, 26.R2, 26.R3, 26.R4, 26.R5 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb` |

### [#27](https://github.com/stockedge/lean-ruby-transpiler/issues/27) (4/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 27.C1, 27.C2, 27.C3, 27.C4 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb` |

### [#28](https://github.com/stockedge/lean-ruby-transpiler/issues/28) (10/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 28.C1, 28.C2, 28.C3, 28.C4, 28.G2, 28.R1, 28.R2, 28.R3, 28.R4, 28.R5 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb` |

### [#29](https://github.com/stockedge/lean-ruby-transpiler/issues/29) (8/9 affected)

| Criteria | Changed or missing paths |
|---|---|
| 29.C1, 29.C2, 29.C3, 29.C4, 29.G2, 29.R1, 29.R2, 29.R3 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb`<br>`lib/rails_formal/verification_portfolio.rb`<br>`rails_formal/assurance/runs/local/spec_views.json` |

### [#30](https://github.com/stockedge/lean-ruby-transpiler/issues/30) (13/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 30.C1, 30.C2, 30.C3, 30.C4, 30.G3, 30.R1, 30.R2, 30.R3, 30.R4, 30.R5 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/semantic_diff.rb` |
| 30.G2, 30.G3, 30.R1, 30.R2, 30.R3, 30.R4, 30.R5 | `lakefile.toml` |
| 30.G1, 30.G3, 30.G5 | `lib/rails_formal/assurance.rb`<br>`lib/rails_formal/proof_carrying.rb` |
| 30.G2 | `test/dependency_registry_test.rb`<br>`test/g_gate_old_commit_repro_test.rb`<br>`test/native_evidence_reexecution_test.rb`<br>`test/pbt_strengthened_test.rb`<br>`test/proof_composition_test.rb`<br>`test/stateful_harness_test.rb`<br>`test/updr_preservation_test.rb` |
| 30.G5 | `lib/rails_formal/assurance_ledger.rb`<br>`lib/rails_formal/assurance_sync.rb` |

### [#32](https://github.com/stockedge/lean-ruby-transpiler/issues/32) (4/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 32.C1, 32.C2, 32.C3, 32.C4 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/semantic_diff.rb` |

### [#33](https://github.com/stockedge/lean-ruby-transpiler/issues/33) (4/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 33.C1, 33.C2, 33.C3, 33.C4 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb`<br>`lib/rails_formal/verification_portfolio.rb`<br>`rails_formal/assurance/runs/local/verification_portfolio.json` |

### [#36](https://github.com/stockedge/lean-ruby-transpiler/issues/36) (11/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 36.C1, 36.C2, 36.C3, 36.C4 | `rails_formal/assurance/runs/local/verification_portfolio.json` |
| 36.C1, 36.C2, 36.C3, 36.C4, 36.G2, 36.R1, 36.R2, 36.R3, 36.R4, 36.R5, 36.S1 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb`<br>`lib/rails_formal/verification_portfolio.rb` |
| 36.G2, 36.R1, 36.R2, 36.R3, 36.R4, 36.R5, 36.S1 | `lib/rails_formal/assurance_sync.rb`<br>`lib/rails_formal/stateful_harness.rb`<br>`rails_formal/assurance/runs/local/review_36_37_38.json` |

### [#37](https://github.com/stockedge/lean-ruby-transpiler/issues/37) (11/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 37.C1, 37.C2, 37.C3, 37.C4 | `rails_formal/assurance/runs/local/verification_portfolio.json` |
| 37.C1, 37.C2, 37.C3, 37.C4, 37.G2, 37.R1, 37.R2, 37.R3, 37.R4, 37.R5, 37.S1 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb`<br>`lib/rails_formal/verification_portfolio.rb` |
| 37.G2, 37.R1, 37.R2, 37.R3, 37.R4, 37.R5, 37.S1 | `lib/rails_formal/assurance_sync.rb`<br>`lib/rails_formal/stateful_harness.rb`<br>`rails_formal/assurance/runs/local/review_36_37_38.json` |

### [#38](https://github.com/stockedge/lean-ruby-transpiler/issues/38) (11/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 38.C1, 38.C2, 38.C3, 38.C4 | `rails_formal/assurance/runs/local/verification_portfolio.json` |
| 38.C1, 38.C2, 38.C3, 38.C4, 38.G2, 38.R1, 38.R2, 38.R3, 38.R4, 38.R5, 38.S1 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb`<br>`lib/rails_formal/verification_portfolio.rb` |
| 38.G2, 38.R1, 38.R2, 38.R3, 38.R4, 38.R5, 38.S1 | `lib/rails_formal/assurance_sync.rb`<br>`lib/rails_formal/stateful_harness.rb`<br>`rails_formal/assurance/runs/local/review_36_37_38.json` |

### [#39](https://github.com/stockedge/lean-ruby-transpiler/issues/39) (4/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 39.C1, 39.C2, 39.C3, 39.C4 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb`<br>`lib/rails_formal/verification_portfolio.rb`<br>`rails_formal/assurance/runs/local/spec_views.json` |

### [#40](https://github.com/stockedge/lean-ruby-transpiler/issues/40) (8/9 affected)

| Criteria | Changed or missing paths |
|---|---|
| 40.C1, 40.C2, 40.C3, 40.C4, 40.G2, 40.R1, 40.R2, 40.R3 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/semantic_diff.rb` |

### [#41](https://github.com/stockedge/lean-ruby-transpiler/issues/41) (4/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 41.C1, 41.C2, 41.C3, 41.C4 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb`<br>`lib/rails_formal/verification_portfolio.rb`<br>`rails_formal/assurance/runs/local/spec_views.json` |

### [#42](https://github.com/stockedge/lean-ruby-transpiler/issues/42) (8/9 affected)

| Criteria | Changed or missing paths |
|---|---|
| 42.C1, 42.C2, 42.C4 | `rails_formal/assurance/runs/local/spec_views.json` |
| 42.C1, 42.C2, 42.C4, 42.G2, 42.R1, 42.R2, 42.R3 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/verification_portfolio.rb` |
| 42.C1, 42.C2, 42.C3, 42.C4, 42.G2, 42.R1, 42.R2, 42.R3 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb` |
| 42.C3 | `rails_example/test/run_stateful_pbt.rb`<br>`rails_example/test/run_stateful_sequence.rb`<br>`test/replay_quint_trace_test.rb` |
| 42.G2, 42.R1, 42.R2, 42.R3 | `rails_formal/assurance/runs/local/review_42_simulator.json` |

### [#44](https://github.com/stockedge/lean-ruby-transpiler/issues/44) (3/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 44.C1, 44.C2, 44.C3 | `lib/rails_formal/proof_carrying.rb`<br>`test/proof_carrying_test.rb` |

### [#45](https://github.com/stockedge/lean-ruby-transpiler/issues/45) (3/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 45.C1, 45.C2, 45.C3 | `lib/rails_formal/proof_carrying.rb`<br>`test/proof_carrying_test.rb` |

### [#46](https://github.com/stockedge/lean-ruby-transpiler/issues/46) (3/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 46.C1, 46.C2, 46.C3 | `lib/rails_formal/proof_carrying.rb`<br>`test/proof_carrying_test.rb` |

### [#47](https://github.com/stockedge/lean-ruby-transpiler/issues/47) (0/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| Unbound | `lib/rails_formal/architecture.rb`<br>`rails_example/test/action_pack_test.rb`<br>`test/evaluation_and_architecture_test.rb`<br>`tools/architecture.rb` |

### [#48](https://github.com/stockedge/lean-ruby-transpiler/issues/48) (3/4 affected)

| Criteria | Changed or missing paths |
|---|---|
| 48.C1, 48.C2, 48.C3 | `external_evaluations/neutral_matrix/matrix.json`<br>`test/neutral_evaluation_test.rb`<br>`tools/evaluate_neutral_matrix.rb` |

### [#52](https://github.com/stockedge/lean-ruby-transpiler/issues/52) (10/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| 52.C1, 52.C2, 52.C3, 52.C4, 52.C5, 52.R1, 52.R2, 52.R3, 52.R4, 52.R5 | `lib/rails_formal/assurance.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`test/assurance_contract_test.rb` |

### [#53](https://github.com/stockedge/lean-ruby-transpiler/issues/53) (9/13 affected)

| Criteria | Changed or missing paths |
|---|---|
| 53.C1, 53.C2, 53.C3, 53.C4, 53.R1, 53.R2, 53.R3, 53.R4, 53.R5 | `lib/rails_formal/proof_carrying.rb` |

### [#58](https://github.com/stockedge/lean-ruby-transpiler/issues/58) (9/13 affected)

| Criteria | Changed or missing paths |
|---|---|
| 58.C1, 58.C2, 58.C3, 58.C4, 58.R1, 58.R2, 58.R3, 58.R4, 58.R5 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb`<br>`lib/rails_formal/verification_portfolio.rb`<br>`rails_formal/assurance/runs/local/verification_portfolio.json` |

### [#59](https://github.com/stockedge/lean-ruby-transpiler/issues/59) (9/13 affected)

| Criteria | Changed or missing paths |
|---|---|
| 59.C1, 59.C2, 59.C3, 59.C4, 59.R1, 59.R2, 59.R3, 59.R4, 59.R5 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb` |
| 59.C1, 59.R1, 59.R5 | `test/policy_synthesis_comparison_test.rb` |
| 59.C4, 59.R3, 59.R4, 59.R5 | `lib/rails_formal/policy_witness_concretizer.rb` |

### [#61](https://github.com/stockedge/lean-ruby-transpiler/issues/61) (9/13 affected)

| Criteria | Changed or missing paths |
|---|---|
| 61.C1, 61.C2, 61.C3, 61.C4, 61.R1, 61.R2, 61.R3, 61.R4, 61.R5 | `lib/rails_formal/proof_carrying.rb`<br>`test/incremental_cache_test.rb` |

### [#62](https://github.com/stockedge/lean-ruby-transpiler/issues/62) (13/14 affected)

| Criteria | Changed or missing paths |
|---|---|
| Unbound | `rails_formal/assurance/sync_gate.md` |
| 62.C1, 62.C2, 62.C3, 62.C4, 62.G2, 62.G3, 62.R1, 62.R2, 62.R3, 62.R4, 62.R5 | `lakefile.toml` |
| 62.G1, 62.G3, 62.G5 | `lib/rails_formal/assurance.rb`<br>`lib/rails_formal/proof_carrying.rb` |
| 62.G2 | `test/dependency_registry_test.rb`<br>`test/g_gate_old_commit_repro_test.rb`<br>`test/native_evidence_reexecution_test.rb`<br>`test/pbt_strengthened_test.rb`<br>`test/proof_composition_test.rb`<br>`test/stateful_harness_test.rb`<br>`test/updr_preservation_test.rb` |
| 62.G5 | `lib/rails_formal/assurance_ledger.rb`<br>`lib/rails_formal/assurance_sync.rb` |

### [#65](https://github.com/stockedge/lean-ruby-transpiler/issues/65) (9/13 affected)

| Criteria | Changed or missing paths |
|---|---|
| 65.C1, 65.C2, 65.C3, 65.C4, 65.R1, 65.R2, 65.R3, 65.R4, 65.R5 | `lib/rails_formal/proof_carrying.rb`<br>`test/change_authorization_test.rb` |

### [#66](https://github.com/stockedge/lean-ruby-transpiler/issues/66) (9/13 affected)

| Criteria | Changed or missing paths |
|---|---|
| 66.C1, 66.C2, 66.C3, 66.C4, 66.R1, 66.R2, 66.R3, 66.R4, 66.R5 | `lib/rails_formal/domain_synthesis.rb`<br>`lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_synthesizer.rb`<br>`lib/rails_formal/proof_carrying.rb`<br>`lib/rails_formal/semantic_diff.rb`<br>`lib/rails_formal/verification_portfolio.rb`<br>`rails_formal/assurance/runs/local/verification_portfolio.json` |
| 66.C2, 66.R3, 66.R5 | `test/updr_veil_test.rb` |

### [#67](https://github.com/stockedge/lean-ruby-transpiler/issues/67) (9/13 affected)

| Criteria | Changed or missing paths |
|---|---|
| 67.C1, 67.C2, 67.C3, 67.C4, 67.R1, 67.R2, 67.R3, 67.R4, 67.R5 | `lib/rails_formal/policy_expression.rb`<br>`lib/rails_formal/policy_expression_backends.rb`<br>`lib/rails_formal/policy_expression_lean_semantics.rb`<br>`lib/rails_formal/policy_expression_typing.rb`<br>`test/policy_expression_backends_test.rb` |

### [#84](https://github.com/stockedge/lean-ruby-transpiler/issues/84) (8/9 affected)

| Criteria | Changed or missing paths |
|---|---|
| 84.SYNC.C1, 84.SYNC.C2, 84.SYNC.C3, 84.SYNC.C4, 84.SYNC.C5, 84.SYNC.C8 | `test/assurance_sync_test.rb` |
| 84.SYNC.C1, 84.SYNC.C2, 84.SYNC.C3, 84.SYNC.C4, 84.SYNC.C5, 84.SYNC.C6, 84.SYNC.C7, 84.SYNC.C8 | `lib/rails_formal/assurance_sync.rb` |
| 84.SYNC.C6, 84.SYNC.C8 | `lib/rails_formal/assurance_reconcile.rb`<br>`test/assurance_reconcile_test.rb` |
| 84.SYNC.C7 | `tools/assurance_sync.rb` |
