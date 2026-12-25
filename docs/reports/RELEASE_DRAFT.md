# Release Draft — SpecYomi (Rails Formal) G4 Prep

Internal local release draft only. No external publication, upload, push, or merge
has been performed or is authorized by this document. External posting and
publication require explicit separate permission.

## Status summary

- Local release-prep checks: executed locally (see
  `rails_formal/evidence/g4_release_readiness.json`).
- Release readiness status: **blocked** while fail-closed checks report open
  findings (notably dependency license policy blockers below).
- Distribution package: built and verified locally with
  `manifest.json`, `SHA256SUMS`, deterministic tar, and bundled `LICENSE`.
- Project license: MIT (`LICENSE` bundled into the distribution as
  `payload/LICENSE`).
- Secret scan: scanned release files and distribution package payload with
  pattern matching; no secret values are written to reports.
- CI: inspected statically only (`ci_executed=false`); no CI workflow was run.
- live real-AI evaluation: blocked/not_run (missing `CF_AI_REVIEW_URL` /
  `CF_AUTH_TOKEN` in this environment; no accuracy claim).
- human evaluation: not_run (0 participants).
- External unseen Rails applications (3+ apps / 50+ questions): not_run.
- measured line reduction: not_measured (`measured=false`; the 50-question
  line-reference figure is a modeled synthetic estimate, not a measurement).
- Demo scope: internal neutral fixture only; saved candidate replay, not real
  AI inference; no external API key required.

## What this release draft covers

1. **Offline demo and transcript**
   - Command: `ruby tools/run_spec_only_demo.rb`
   - Writes `rails_formal/evidence/work8_end_to_end_demo.json`,
     `rails_formal/evidence/work8_understanding_50q_report.json`, and
     `rails_formal/evidence/g4_offline_demo_transcript.json`.
   - The transcript records explicit scope labels and the actual captured
     stdout lines, plus a deterministic semantic digest.
2. **Bilingual top summaries**
   - `README.md` and `README.ja.md` place target users, run command, output
     example, proof scope, boundaries/non-claims, and reproduction steps at the
     top.
3. **Standalone distribution**
   - `ruby tools/gap_212_distribution.rb build --output <dir> --version v1`
     builds and verifies the standalone CLI package.
   - `LICENSE` is included in the package payload and declared in
     `manifest.json`; publication tooling remains excluded
     (`publication_included=false`).
4. **License and dependency inspection**
   - Project license check: MIT text present.
   - Dependency inventory: `ml50/ci_plan.json` validates and
     `ml50/locked.spdx.json` lock-input SHA-256 bindings match the checkout.
   - Dependency license policy scan: fail-closed against the declared policy.
     Current known blockers: four components in the full locked SBOM resolve to
     `BlueOak-1.0.0`, which is not on the declared allow-list (`tar`, `chownr`,
     `minipass`, `yallist` from the Quint npm lock). Policy approval or
     dependency replacement is a human release decision; the policy was not
     weakened to force a pass.
5. **Secret inclusion scan**
   - Release documents, demo/library files, work8 evidence, and all bundled
     distribution files are scanned for credential patterns; findings report
     only label/pattern identifiers, never raw secret values.
6. **CI static inspection (not executed)**
   - `.github/workflows/lean_action_ci.yml` declares read-only top-level
     permissions, does not use `pull_request_target`, grants no write
     permissions, does not reference repository secrets, and invokes the core
     G4/release tests.
7. **Saved-candidate replay vs real AI disclosure**
   - README summaries, demo evidence, transcript, and the blocked real-AI report
     explicitly separate internal saved-candidate replay from live real-AI
     inference and from human evaluation.

## Reproduce locally

```bash
ruby tools/run_spec_only_demo.rb
ruby tools/gap_50_release_gate.rb release-readiness --output rails_formal/evidence/g4_release_readiness.json
```

Targeted local tests (not a substitute for full CI):

```bash
ruby -w test/g4_offline_demo_transcript_test.rb
ruby -w test/g4_release_readiness_test.rb
ruby -w test/understanding_debt_eval_test.rb
ruby -w test/work8_real_ai_eval_test.rb
```

## Remaining blockers / not run

- Dependency license policy: resolve or explicitly approve the `BlueOak-1.0.0`
  Quint npm components; until then release readiness stays `blocked`.
- Live real-AI evaluation: blocked by missing external endpoint credentials;
  must remain `blocked_missing_env`/`not_run` and must not report accuracy.
- External 3+ unseen Rails apps / 50+ questions and human evaluation: `not_run`.
- Full CI (`scripts/verify_all.sh` / GitHub workflow) and external publication:
  not executed here. No push or merge was performed.

## License

MIT. See `LICENSE` (also bundled as `payload/LICENSE` in the standalone
distribution).
