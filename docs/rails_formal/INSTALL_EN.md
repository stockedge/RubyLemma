# RailsFormal Diagnostic CLI Installation, Offline Operation, Upgrade, and Recovery Guide (Issue #212)

This document records the procedure to build, verify, install offline, upgrade,
roll back, and recover the standalone CLI distribution of the Issue #198 static
read-only diagnostic engine (`RailsFormal::ReadOnlyInventory`). Actual public
publishing or upload is not part of this work.

## 1. Distribution Package and Bundled Contents (OPS4.C1)

- Format: self-contained directory plus `manifest.json`, `SHA256SUMS`, and a
  deterministic POSIX tar (`<output>.tar` / `<output>.tar.sha256`). This is a
  standalone CLI distribution, not a published RubyGem.
- Supported OS: Linux, macOS, and Windows.
- Ruby: `>= 3.2` (CI tested: 3.4.13 / 4.0.10). The Ruby runtime itself is not
  bundled and must be supplied separately.
- Dependencies (fixed versions):
  - `prism` 1.9.0 (required, pre-fetched gem; no runtime network fetch)
  - `rbs` 4.1.3 (optional, pre-fetched gem; missing marks RBS files `unparsed`)
  - `psych` (Ruby standard library, required)
  - `git` (optional host tool; only read-only HEAD / status queries)
- Disk: `contents.total_bytes` and `contents.required_disk_bytes` in
  `manifest.json` record the required capacity before verifying `SHA256SUMS`.
- Bundled: `payload/bin/rails_formal_diagnose.rb`,
  `payload/lib/rails_formal/gap_212_distribution.rb`,
  `payload/lib/rails_formal/checkout_git.rb`,
  `payload/lib/rails_formal/read_only_inventory.rb`,
  `payload/lib/rails_formal/offline_guard.rb`, `payload/LICENSE`, both install guides, and
  `payload/VERSION`.
- Not bundled: the development checkout, the target Rails project, databases,
  the Lean toolchain, `.git`, and any upload/publish tooling.
- `manifest.json` records the target commit, version (`1.0.0`=v1 / `2.0.0`=v2),
  supported OS, Ruby requirement, fixed dependency versions, SHA-256 and size of
  every bundled file, and separately required runtime components.

## 2. Offline Installation and Network Blocking (OPS4.C2)

- Installation targets an empty directory and must not reference the development
  checkout.
- Before installation, `verify` checks `manifest.json`, `SHA256SUMS`, the
  SHA-256 of every bundled file, supported OS, Ruby version, and required
  dependencies. Missing dependencies, corrupt packages, and unsupported versions
  never succeed.
- Offline: the diagnosis subprocess sets `RAILS_FORMAL_OFFLINE=1`,
  `DISABLE_NETWORK=1`, `NETWORK_ALLOWED=0`,
  `HTTP_PROXY`/`HTTPS_PROXY`/`ALL_PROXY=http://127.0.0.1:9`, and `NO_PROXY=`,
  while `OfflineGuard` denies `TCPSocket`/`UDPSocket`/`Socket.tcp`/`Socket.udp`/
  `Socket.getaddrinfo`. No external transmission is attempted.

## 3. Read-only Diagnosis of an External Neutral Rails Project (OPS4.C2)

- Diagnosis runs with one command, never loads or executes target Ruby code,
  never opens or migrates a database, and writes nothing inside the target.
- Before and after diagnosis it records the complete regular-file list, sizes,
  and SHA-256 digests (excluding `.git` internals), Git HEAD/status state, and
  database-file SHA-256 digests, and verifies they are unchanged.
- JSON (`--format json`) provides machine-readable output; `--format text` and
  `human_explanation` provide the human-readable explanation.

## 4. Upgrade, Rollback, and Automatic Recovery from a Corrupt Update (OPS4.C3)

- After installing v1 (`1.0.0`), `upgrade` to v2 (`2.0.0`) preserves `config`
  and marks old evidence `invalidated` with
  `invalidation_reason=version_changed`.
- `rollback --version v1` returns from v2 to v1, invalidates v2 evidence, and
  does not silently reactivate old v1 evidence. Re-run `diagnose` after recovery
  to record re-verified evidence.
- When a corrupt update package is passed to `upgrade`, verification fails
  before activation, the existing version directory and state remain intact, and
  automatic recovery reports `recovered_after_failed_update` with exit code 1.
  Confirm the existing version with `verify-install` and a fresh `diagnose`.
- Updates are verified in a staging directory before replacement so an existing
  version is never lost.

## 5. Comparison with the #198 Reference and Tamper Detection (OPS4.C4)

- `diagnose-dev` runs the #198 `RailsFormal::ReadOnlyInventory` reference on the
  same input; `diagnose` runs the bundled script from the installed package.
- `compare` compares the verdict (`verdict` / `verdict_digest`) excluding
  execution metadata (tool_origin, package_version, manifest, host paths, and
  timestamps). It reports `matched` on agreement and `mismatched` with an
  explanation of each difference.
- Intentional tampering is detected as `mismatched` and never treated as success:
  a changed target file input, a tampered distribution report, or an inconsistent
  `verdict_digest` all fail the comparison.

## 6. Limitations and Counterexamples

- Diagnosis is a static read-only inventory; it does not prove runtime behavior
  or whole-application equivalence.
- Missing dependencies, corrupt artifacts, unsupported versions, output paths
  inside the target, secrets, and symlinks in the target are rejected.
- Network blocking is in-process via environment variables and a Ruby socket
  hook, not an OS-level firewall.
- Counterexample fixtures: corrupt tar (`digest_mismatch`), missing dependency
  (`missing_dependency`), unsupported Ruby (`unsupported_ruby`), and tampered
  target file (`verdicts_differ`).
- No real publishing or external upload is performed; evidence uses neutral
  fixtures only.

## 7. Executable Command Procedure (shared by JA and EN)

The following commands use `$WORK` as a temporary work directory and `$TARGET`
as an external neutral Rails project. `# expect_exit=1` marks a corrupt update
that is automatically recovered while still returning failure exit code 1.

```rf212-commands
ruby tools/gap_212_distribution.rb build --output "$WORK/dist/v1" --version v1
ruby tools/gap_212_distribution.rb verify --package "$WORK/dist/v1.tar"
ruby tools/gap_212_distribution.rb install --package "$WORK/dist/v1.tar" --install-root "$WORK/install" --offline
ruby tools/gap_212_distribution.rb verify-install --install-root "$WORK/install"
ruby tools/gap_212_distribution.rb diagnose-dev --target "$TARGET" --output "$WORK/dev-report.json" --repository neutral_doc_app
ruby tools/gap_212_distribution.rb diagnose --install-root "$WORK/install" --target "$TARGET" --output "$WORK/v1-report.json" --repository neutral_doc_app --offline
ruby tools/gap_212_distribution.rb compare --reference "$WORK/dev-report.json" --candidate "$WORK/v1-report.json"
ruby tools/gap_212_distribution.rb build --output "$WORK/dist/v2" --version v2
ruby -e "File.binwrite(ARGV[1], File.binread(ARGV[0])[0, 32])" "$WORK/dist/v2.tar" "$WORK/corrupt-v2.tar"
ruby tools/gap_212_distribution.rb upgrade --package "$WORK/corrupt-v2.tar" --install-root "$WORK/install" --offline # expect_exit=1
ruby tools/gap_212_distribution.rb verify-install --install-root "$WORK/install"
ruby tools/gap_212_distribution.rb diagnose --install-root "$WORK/install" --target "$TARGET" --output "$WORK/recovered-report.json" --repository neutral_doc_app --offline
ruby tools/gap_212_distribution.rb upgrade --package "$WORK/dist/v2.tar" --install-root "$WORK/install" --offline
ruby tools/gap_212_distribution.rb diagnose --install-root "$WORK/install" --target "$TARGET" --output "$WORK/v2-report.json" --repository neutral_doc_app --offline
ruby tools/gap_212_distribution.rb compare --reference "$WORK/dev-report.json" --candidate "$WORK/v2-report.json"
ruby tools/gap_212_distribution.rb rollback --install-root "$WORK/install" --version v1
ruby tools/gap_212_distribution.rb verify-install --install-root "$WORK/install"
ruby tools/gap_212_distribution.rb diagnose --install-root "$WORK/install" --target "$TARGET" --output "$WORK/v1-restored-report.json" --repository neutral_doc_app --offline
ruby tools/gap_212_distribution.rb compare --reference "$WORK/dev-report.json" --candidate "$WORK/v1-restored-report.json"
```

## Local Distribution History Receipt (Issues #84 and #212)

Run `bash test/integration/distribution_history.sh` from a Linux checkout with
the required namespace permissions and local Git objects for the old and
current revisions. The isolated run writes `receipt.json` and fixed evidence
files into the printed private `/tmp/rails-history.*` directory.

Validate the record later with:

```sh
ruby tools/validate_distribution_history_receipt.rb /tmp/rails-history.XXXXXX/receipt.json
```

The validator checks commit bindings, install/upgrade/rollback diagnoses and
manifests, unchanged Git/database/target snapshots, offline evidence (the
diagnosis guard's reported connection-attempt counters and namespace interface
snapshot), the rejected checkout-dependent package, and each listed SHA-256.
It reads JSON and files only; it does not execute commands or grant approval,
attestation, or issue-close eligibility. The local receipt is not signed, so
its provenance depends on the environment that produced it.

## 8. Exit Codes and Evidence

- Exit codes: `0` success, `1` rejected verification/comparison mismatch/recovered
  corrupt update, `2` invalid input or arguments, `3` read-only policy rejection,
  `124` timeout.
- CI runs both JA and EN command blocks through `verify-docs` and checks every
  expected exit code.
- Evidence is recorded in `rails_formal/evidence/gap_212_evidence.json` with
  issue/criterion IDs, commit, versions, commands, exit codes, input/output
  SHA-256, not-run status, limitations, and TCB.
