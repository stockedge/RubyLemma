# Real native tool-run evidence (#21 / DEP-02, #60)

This directory contains neutral, reproducible evidence that the dependency
registry consumes actual C and Rust verifier runs. It does not prove a
production Gem.

The evidence is accepted at S4 only when all of the following hold:

- the run has a detached RSA-SHA256 signature over a canonical
  `native_tool_run_attestation`; the key is pinned in
  `rails_formal/native_evidence_trust.json` with purpose, principal,
  tool/language/scope permissions, and a validity window;
- the attestation binds the reviewed contract digest, dependency id/gem/
  version/operation, source digest, FFI-boundary digest, harness digest,
  verifier tool/version/argv, run id, target commit, input/output digests,
  certificate digest, and external trust record;
- the target commit contains the attested source blobs;
- a structured certificate maps every contract `proof_obligations` entry to a
  successful property and explicitly accounts for every FFI aspect; unchecked
  or non-applicable aspects remain listed;
- the captured output contains success evidence and no failure/timeout/unknown
  evidence.

The signature and attestation are external trust records. The Lean kernel does
not replay CBMC or Kani proofs.

## Contents

| File | Purpose |
| --- | --- |
| `c_digest_cbmc_harness.c` | CBMC harness for `test/fixtures/contracts/c_digest_stub.c`. |
| `c_digest_cbmc_proof.txt` | Captured stdout/stderr of the passing CBMC 6.11.0 run. |
| `c_digest_cbmc_certificate.json` | Structured certificate: property list, boundary coverage, digests, trust. |
| `c_digest_cbmc_attestation.json` | Signed execution attestation. |
| `c_digest_cbmc_attestation.sig` | Base64 detached RSA-SHA256 signature over canonical attestation JSON. |
| `c_digest_cbmc_failed_harness.c` | Deliberately false FNV-1a assertion. |
| `c_digest_cbmc_failed.txt` | Captured output of the real failing CBMC 6.11.0 run. |
| `c_digest_cbmc_failed_certificate.json` | Certificate for the failed run; used only by negative tests. |
| `c_digest_cbmc_failed_attestation.json` | Signed attestation for the real failed run. |
| `c_digest_cbmc_failed_attestation.sig` | Signature for the failed-run attestation. |
| `native_auth_kani_proof.rs` | Kani harness for `test/fixtures/contracts/native_auth_stub.rs`. |
| `native_auth_kani_proof.txt` | Captured output of the passing Kani 0.68.0 run. |
| `native_auth_kani_certificate.json` | Structured certificate for the Kani run. |
| `native_auth_kani_attestation.json` | Signed Kani execution attestation. |
| `native_auth_kani_attestation.sig` | Kani attestation signature. |
| `native_auth_kani_failed_proof.rs` | Deliberately false self-approval assertion. |
| `native_auth_kani_failed_run.txt` | Captured output of the real failing Kani 0.68.0 run. |
| `native_auth_kani_failed_certificate.json` | Certificate for the failed Kani run; negative tests only. |
| `native_auth_kani_failed_attestation.json` | Signed attestation for the real failed Kani run. |
| `native_auth_kani_failed_attestation.sig` | Signature for the failed Kani attestation. |
| `native_evidence_contract.json` | Positive dependency contract with `proof_obligations`. |
| `native_evidence_verification.json` | Native registry with signed positive `tool_run` records. |
| `native_evidence_contract_failed.json` | Contract for the real failed-run negative tests. |
| `native_evidence_verification_failed.json` | Native registry with signed failed `tool_run` records. |
| `verus_allowed_spec.rs` | Neutral Verus smoke proof (not target-commit-bound Gem evidence). |
| `verus_allowed_spec_output.json` | Real Verus 0.2026.12.06 `--output-json` result: 2 verified, 0 errors. |
| `verus_allowed_failed_spec.rs` | Deliberately false Verus postcondition. |
| `verus_allowed_failed_spec_output.json` | Real Verus failure result: 1 verified, 1 error. |

The synthetic fixtures `test/fixtures/contracts/native_auth_verification.json`
and `test/fixtures/contracts/native_auth_kani.txt` are deliberately separate:
they exercise certificate binding and must never be promoted to S4.

## Exact commands

CBMC 6.11.0 (the CBMC pinned by Kani 0.68.0), executed in WSL Ubuntu from this
directory with Kani's bin directory first on `PATH`:

```bash
export PATH=/opt/kani/kani-0.68.0/bin:$PATH

cbmc \
  --function check_fixture_digest_all \
  --unwind 8 \
  --bounds-check \
  --pointer-check \
  c_digest_cbmc_harness.c > c_digest_cbmc_proof.txt 2>&1
# exit 0, "VERIFICATION SUCCESSFUL"

cbmc \
  --function check_deliberately_failing_vector \
  --unwind 8 \
  --bounds-check \
  --pointer-check \
  c_digest_cbmc_failed_harness.c > c_digest_cbmc_failed.txt 2>&1
# exit 10, "VERIFICATION FAILED"
```

Kani 0.68.0, executed in WSL Ubuntu from this directory:

```bash
export PATH=/opt/kani/kani-0.68.0/bin:$PATH
export LD_LIBRARY_PATH=/opt/rustup/toolchains/nightly-2026-08-21-x86_64-unknown-linux-gnu/lib
export RUSTUP_TOOLCHAIN=nightly-2026-08-21

kani-driver --output-format terse native_auth_kani_proof.rs > native_auth_kani_proof.txt 2>&1
# exit 0, "Complete - 2 successfully verified harnesses, 0 failures, 2 total"

kani-driver --output-format terse native_auth_kani_failed_proof.rs > native_auth_kani_failed_run.txt 2>&1
# exit 1, "VERIFICATION:- FAILED", "1 failures"
```

The standalone 0.68.0 bundle ships `kani-driver` but no `kani` symlink. The
attestation records `tool: kani` and `command: [kani-driver, ...]`; the
validator accepts `kani-driver` as the Kani executable.

## Kani environment note

The installed Kani 0.68.0 standalone bundle did not ship `librustc_driver`; the
driver initially failed with:

```text
kani-compiler: error while loading shared libraries:
librustc_driver-59857489213b2a36.so: cannot open shared object file
```

The fix is to install the pinned nightly toolchain with the `rustc-dev`
component and point `LD_LIBRARY_PATH` at its `lib` directory:

```bash
rustup toolchain install nightly-2026-08-21 --profile minimal --component rustc-dev
```

Kani 0.68.0 also pins CBMC 6.11.0. The bundle at
`/opt/kani/kani-0.68.0/bin/cbmc` is 6.11.0, so putting that directory first on
`PATH` avoids the warning about the system CBMC 6.6.0.

## Attestation trust root

`rails_formal/native_evidence_trust.json` pins the neutral-evidence public key.
The matching private key is intentionally not committed. A new attestation
requires the out-of-band signing key; changing the trust root or key scope is a
review decision and is not something a fixture writer can do by editing the
native registry alone.

The attestation `runner` block records the trusted runner id, principal,
working directory, WSL transport, and environment. Each signature covers the
canonical attestation JSON, so changing the target commit, dependency contract
digest, version, operation, boundary, source, harness, certificate, output,
proof properties, or trust scope invalidates the signature.

## Verification

```bash
ruby tools/verify_native_evidence.rb \
  --contract test/fixtures/contracts/native_evidence/native_evidence_contract.json \
  --lockfile test/fixtures/contracts/multi_gem.lock \
  --native test/fixtures/contracts/native_evidence/native_evidence_verification.json \
  --reexecute
```

`--reexecute` runs every attested argv through the recorded WSL runner and
requires the same exit status, a success scan, and the presence of every
attested property/harness name. CBMC's normalized output digest must also
match. The focused regression test is
`ruby -w test/native_evidence_reexecution_test.rb`; it skips explicitly when WSL
is unavailable. A skip is not proof and must be bound by the clean-runner gate.

## Scope, unsupported verifiers, and trust boundary

- Both source files are neutral stand-ins, not production Gems.
- The CBMC harness checks memory safety for buffers of length 0..4, the empty
  FNV-1a offset basis, an arbitrary one-byte FNV-1a step, and the published
  `"abc"` test vector. It does not symbolically prove long FNV-1a chains.
- The Kani harness checks `allowed(id, id) == false` and
  `allowed(actor, applicant) == (actor != applicant)` for arbitrary `u64`
  inputs.
- The failed CBMC and Kani runs are real external executions. Their signed
  attestations preserve `exit_status` 10/1 and failure properties; the registry
  rejects them and caps the contract below S4.
- `thread_safety` is declared `not_claimed` for the neutral FFI boundaries and
  is recorded as a `not_applicable` coverage entry with a reason. Concurrency is
  outside this fixture's proof scope.
- CBMC and Kani results are external trust records. The Lean kernel does not
  replay the SAT certificate or Kani's CBMC proof.
- `verus.exe` (0.2026.12.06.d8ac11a) is installed on the analysis host and was
  used for a neutral smoke proof, but this evidence set does not claim a Verus
  certificate. `verifier_support` records it as `available_not_used`.
- Frama-C is not installed on the trusted runner. `verifier_support` records it
  as `unsupported`; a Frama-C claim without a signed, target-bound, inspectable
  certificate is rejected.
- The target commit (`635cdb1...`) binds the reviewed source snapshot. Harness,
  certificate, output, and attestation files may be added by the evidence
  commit and are bound by their signed digests.
