# Git Worktree Hygiene Inventory (W209)

- **Mode**: Non-destructive audit (`destructive_actions_performed: 0`, `user_paths_redacted: true`)
- **Base ref**: `main`
- **Total worktrees audited**: 1
- **Summary**:
  - `primary_workspace`: 1
  - `clean_merged_safe_to_remove`: 0
  - `ghost_prunable`: 0
  - `dirty_wip_preserve` (protected): 0
  - `unmerged_ahead_preserve` (protected): 0

| Label | Branch | HEAD | Dirty | Ahead | Missing in Base | Classification | Action |
|---|---|---|---:|---:|---:|---|---|
| `lean-ruby-transpiler` | `feat/opt-track-1-w211-w216` | `0792491b` | 2 | 1 | 0 | `primary_workspace` | keep (primary) |

## Legacy 22-Worktree Triage & Integration Ledger (W214)

All 22 legacy worktrees were losslessly backed up outside the repository (`tracked.diff`, copied modified/untracked files, and `git bundle` for every unmerged branch) before safe removal, then individually triaged against `main` (`a91c3813`):

| Legacy Worktree | Branch | Decision | Reason / Verification |
|---|---|---|---|
| `gap-37-r` | `(detached)` | **Integrated** | Strengthened GAP.37 liveness/fairness checks; `test/gap_37_model_check_soundness_test.rb`: 6 runs, 247 assertions, 0 failures |
| `replay211` | `codex/211-replay` | **Integrated** | Strengthened GAP.211 RSpec subprocess replay; `test/gap_211_pbt_test.rb`: 15 runs, 795 assertions, 0 failures |
| `gen-w02` | `gen/w02` | **Partially Integrated (`Rails/Gen02.lean`)** | Added missing `Rails/Gen02.lean` (8 zero-axiom theorems, `lake build Rails.Gen02` exit 0); Ruby `gen02.rb` on `main` was newer |
| `agent-ml50-ir-a` | `agent/ml50-ir-a` | **Integrated** | Added `LeanRuby/IR/{Cfg,Numeric}.lean`, `ml50_ir/*`, oracle tests; `lake build` exit 0, `test/ml50_ir_oracle_test.rb` exit 0 |
| `agent-ml50-ir-b` | `agent/ml50-ir-b` | **Integrated** | Added `Rails/ML50/{Concurrency,EffectState,Relational}.lean`, `lib/rails_formal/ml50_ir/*`, Quint & tests; `test/ml50_ir_test.rb`: 22 runs, 176 assertions, 0 failures |
| `agent-ml50-ir-c` | `agent/ml50-ir-c` | **Integrated** | Added `ML50IR.lean`, `ML50IR/{External,Functional,Hardware,Memory,Refinement}.lean`, `lib/ml50ir/*`, 7 test suites (49 runs, 764 assertions, 0 failures) |
| `gen-inventory`, `gen-matchers`, `gen-syntax` | `gen/*` | **Already in `main`** | Byte-identical to `main` |
| `gen-integration`, `gen-tuple`, `gen-w03`..`gen-w09` | `gen/*` | **Superseded by `main`** | Older pre-W26/W55 snapshots; `main` holds newer implementations & tests |
| `agent-assurance-final3` | `agent/assurance-final3` | **Superseded by `main`** | Older Dec 13 assurance snapshot; all 55 files superseded by later `main` rebinds |
| `agent-ml50-core`, `agent-ml50-oracle` | `agent/ml50-*` | **Superseded by `main`** | `main` evolved `lib/ml50/{adapters,benchmark,conformance}.rb` beyond Dec 13 snapshots |
| `agent-ml50-semantics` | `agent/ml50-semantics` | **Superseded by `main`** | `main` already hosts `ML50` library under `formal/ML50/` (`lakefile.toml` `srcDir = "formal"`) and `ml50/README.md` |

## Local Branch Cleanup Ledger (W221)

- **Merged stale local branches safely deleted (`git branch -d`)**: 40
- **Unmerged stale local branches losslessly bundled (`git bundle create`) outside the repo before deletion**: 9 (`agent/assurance-final3`, `agent/assurance-ml50`, `agent/ml50-core`, `agent/ml50-ir-a`, `agent/ml50-ir-b`, `agent/ml50-ir-c`, `agent/ml50-oracle`, `agent/ml50-semantics`, `rf03/work8-real-ai-understanding-eval`)
- **Remaining persistent local branches**: `main` (plus active PR feature branch only)
- **Zero-data-loss guarantee**: Every deleted unmerged branch has a SHA-256-verified `.bundle` archive stored locally outside the git working tree (`branch_cleanup_manifest.json`).
