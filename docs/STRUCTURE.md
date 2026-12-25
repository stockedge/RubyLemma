# Repository structure

RubyLemma is a monorepo. The conceptual components map to the current
directories as follows.

| Concept | Current location | Notes |
|---|---|---|
| Core specification model | `LeanRuby/`, `formal/` | Lean 4 libraries; module paths are fixed by `lakefile.toml` |
| Ruby analysis / extraction | `lib/rails_formal/`, `tools/` | RSpec/Minitest expectation extraction and workflow CLI |
| Rails / ActiveRecord replay | `Rails/`, `rails_example/`, `rails_formal/` | Formal Rails models, example app, evidence |
| Lean proofs | `LeanRuby/`, `Rails/`, `ImportedExamples/`, `RubyLeanBridge/` | Lake library roots (`LeanRuby.lean`, `Rails.lean`, …) |
| Quint state exploration | `tools/rspec_to_quint.rb`, `tools/verify_rspec_quint.sh` | See `QUINT_TRANSLATION_PROOF_SCOPE.md` |
| CLI | `Main.lean` (`lean_ruby`), `tools/spec_workflow.rb` | |
| Examples / playground | `Examples/`, `import_examples/`, `rails_example/` | |
| Benchmarks / evaluations | `external_evaluations/`, `audit/` | Evidence snapshots; paths are referenced by hash-checked manifests |
| ML50 multi-language work | `formal/ML50/`, `ml50/`, `adapters/ml50/`, `schema/ml50/`, `lib/ml50/` | Per-language CI workflows under `.github/workflows/ml50-*.yml` |
| Vendored semantics | `vendor/ruby-lean/` | Path dependency in `lakefile.toml` |
| Tests | `test/` | Ruby, Python, and Lean checks |
| Documentation | `docs/` | `docs/internals/` technical reference, `docs/ml50/`, `docs/rails_formal/`, `docs/reports/` |

## Why code directories keep their current names

- Lake library names (`LeanRuby`, `Rails`, `Examples`, `ImportedExamples`,
  `ML50`, `RubyLeanBridge`) determine Lean module paths; renaming the
  directories would rename every module and import.
- CI workflows reference `tools/`, `test/`, `lib/`, `scripts/`, and
  `rails_example/` paths directly (hundreds of occurrences).
- Evidence manifests (`FORMAL_BOUNDARIES.json`, `rails_formal/evidence/`,
  `audit/`) record repository paths together with content hashes; moving
  referenced files would invalidate recorded evidence.

Root-level status reports (`RAILS_FORMAL_*.md`, `VEIL_VALIDATION_STATUS.md`,
`ISSUE_RESOLUTION_GOAL.md`, `QUINT_TRANSLATION_PROOF_SCOPE.md`) therefore
stay at the root: they are referenced by tests and evidence manifests. Unreferenced reports live in
`docs/reports/`.
