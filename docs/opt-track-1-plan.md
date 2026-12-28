# Plan: Optional Track 1 Complete Expansion (W211–W216)

Base commit: `main` (`a91c3813`)
Integration branch: `feat/opt-track-1-w211-w216`

## Scope
1. **W211 (1.1)**: Totalize the final 3 `partial` functions in `LeanRuby/Emit/` (`Adt.lean`: `printTypeGuard`, `adtsReachableFrom`; `Program.lean`: `findDefect`) achieving **0 `partial` across the entire `LeanRuby/Emit/` directory**, plus `LeanRuby/Emit/EmitterTotalProofs.lean` (6 direct kernel theorems) and live Prism + CRuby 3.4.13 probes (`tools/cap_emit_zero_partial.rb`).
2. **W212 (1.2)**: External MySQL InnoDB / Redis RESP2 / Kafka Consumer-Group semantics in `Rails/ExternalBrokerMysqlSemantics.lean` (6 theorems) + real RESP2 wire-protocol loopback probe & honest binary/daemon discovery (`tools/external_broker_mysql_probe.rb`) keeping uninstalled MySQL/Redis/Kafka servers strictly `blocked_not_installed`.
3. **W213 (1.3)**: Direct Prism 2.1.0 AST extraction & verification on a real public MIT-licensed upstream Rails repository (`ankane/blazer`, pinned commit `275d03732cf2675b57b6865aa1b5c937bdbc8159`, ephemerally cloned and auto-deleted in `ensure`, zero third-party source committed) + `Rails/RealOssRailsExtraction.lean` (6 theorems) + `tools/real_oss_rails_extraction.rb`.
4. **W214 (1.4)**: Lossless local archival backup (patches + untracked file snapshots + `git bundle` for all unmerged branches + SHA-256 manifest) followed by safe cleanup of all 22 old protected worktrees, updating `docs/worktree-hygiene-audit.md` and adding archive verification support to `WorktreeHygieneAudit`.
5. **W215 (1.5)**: Expand direct CRuby 3.4.13 `DEFINE_INSN` (`insns.def`) parser and operational semantics from 12 to **30 core instructions** in `Rails/CrubyInsnsDef30.lean` (6 theorems) + live CRuby 3.4.13 VM verifier (`tools/cruby_insns_def_30.rb`).
6. **W216**: Unified auditor (`tools/opt_track1_audit.rb`) verifying all 24 new Lean theorems (standard axioms only, 0 forbidden tokens, 0 `partial` across ALL of `LeanRuby/Emit/`), live probes across all 5 tracks, 0 PII/user-path leaks, and honest boundaries.
