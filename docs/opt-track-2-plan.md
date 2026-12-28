# Plan: Optional Track 2 Complete Expansion (W217–W222)

Base commit: `main` (`13e322ea`)
Integration branch: `feat/opt-track-2-w217-w222`

## Scope
1. **W217**: Eliminate all 10 remaining `partial def`s in `LeanRuby/Frontend/` (`AdtExtract.lean`, `Collect.lean`, `Lower.lean`, `TypeLower.lean`) -> **0 `partial` across `LeanRuby/Frontend/`, `LeanRuby/IR/`, and `LeanRuby/Emit/`**, plus `LeanRuby/Frontend/FrontendTotalProofs.lean` (6 direct kernel theorems) and `tools/cap_frontend_zero_partial.rb`.
2. **W218**: Eliminate all 55 remaining `partial def`s in `LeanRuby/RubyImport/` (`EffectImport.lean`, `Elaborate.lean`, `LeanPrinter.lean`, `Lift.lean`, `ParsePrism.lean`, `Rbs.lean`) -> **0 `partial` across the ENTIRE `LeanRuby/` codebase**, plus `LeanRuby/RubyImport/RubyImportTotalProofs.lean` (6 direct kernel theorems) and `tools/cap_rubyimport_zero_partial.rb`.
3. **W219**: Expand direct CRuby 3.4.13 `DEFINE_INSN` (`insns.def`) parser and operational semantics from 30 to **60 authentic CRuby 3.4.13 base instructions** (54.5% of all 110 base YARV opcodes) in `Rails/CrubyInsnsDef60.lean` (6 kernel theorems) + live CRuby 3.4.13 VM verifier (`tools/cruby_insns_def_60.rb`).
4. **W220**: Direct Prism 2.1.0 AST extraction & Lean verification on two additional real public MIT-licensed upstream Rails repositories (`varvet/pundit` pinned SHA `ea9e31a2d7993f038ee52b94ccc9c7411637ba89` and `heartcombo/devise` pinned SHA `05811fb8366edd08874111d0f6fb44543e1c91ef`, ephemerally cloned and auto-deleted in `ensure`, zero third-party source committed) + `Rails/RealOssPunditDeviseExtraction.lean` (6 kernel theorems) + `tools/real_oss_pundit_devise_extraction.rb`.
5. **W221**: Lossless `git bundle` backup of the 2 remaining unbundled unmerged branches (`agent/assurance-ml50`, `rf03/work8-real-ai-understanding-eval`) + safe deletion of all 49 stale local branches + branch hygiene audit in `WorktreeHygieneAudit` + `.github/workflows/lean_action_ci.yml` verification wiring.
6. **W222**: Unified auditor (`tools/opt_track2_audit.rb`) verifying **0 `partial` across ALL `.lean` files in `LeanRuby/`**, all 24 new Lean theorems (standard axioms only, 0 forbidden tokens), live probes across all 5 tracks, 0 PII/user-path leaks, and honest boundaries.
