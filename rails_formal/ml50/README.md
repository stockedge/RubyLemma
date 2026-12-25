# ML50 language catalog and capability dashboard

This directory implements the foundation slices of

- **#86 / ML50-01** — fixed 50-language snapshot and evidence-backed capability matrix
- **#109 / ML50-24** — public language list, capability dashboard, and CLI

It does not implement a language adapter, a Lean theorem, or a language issue
from #110–#159. The capability matrix therefore reports every ML50 capability
cell as **blocked**. That is intentional: the foundation must not convert a
native quickstart, a parser, or a manual checklist into a semantic-preservation
claim.

## Status

| Item | Value |
| --- | --- |
| Snapshot ID | `tiobe-2026-08-provisional` |
| Observed TIOBE month | `2026-08` |
| Target month required by the Epic | `2026-12` |
| Snapshot status | **provisional** |
| Languages | **50** |
| Capability cells | **200** (50 languages × 2 directions × 2 features) |
| Successful capability cells | **0** |
| Languages with a compatible observed toolchain | **9** |
| Languages with a passing native quickstart | **8** |
| Blocked or version-mismatched toolchains | **41** |

The official TIOBE page was captured on 2026-12-13 and exposed the **2026-12**
edition. It is not applied: the Epic has not approved the seven language
additions and seven drops required by that month. The capture is preserved in
`observations/tiobe-2026-12.json` with `status: unapproved` and
`applied: false`; the validator rejects applying it without approval. The
registered 2026-08 set from Epic #85 remains the provisional target, exactly as
the Epic requires.

The December observation records the raw response SHA-256 and byte count:

- `raw_html_sha256`: `6e704294a842f92b1c4053dd54d89451ba3b6faa494d2036a22b74c471c32bb9`
- `raw_html_bytes`: `135964`

December added `ML`, `Wolfram`, `Xojo`, `XSLT`, `MS-DOS batch`, `Solidity`, and
`SystemVerilog`; it dropped `Caml`, `GML`, `VHDL`, `PowerShell`, `Zig`,
`C shell`, and `X++`. Adding issues and approving substitutions is an Epic
change, not a side effect of this catalog.

[Issue #160](https://github.com/stockedge/RubyLemma/issues/160)
tracks the proposed changes. Of the 43 continuing languages, 35 moved and
eight kept their ranks. The [rank comparison](observations/target-diff-2026-12.json)
joins by language name. New entries have no previous ID or issue.

```sh
ruby tools/ml50.rb diff --json rails_formal/ml50/observations/target-diff-2026-12.json
ruby tools/ml50.rb check
```

The validator compares canonical JSON digests against the registered
snapshot, adapter registry and observed December table. These pins detect
changes to candidate data. They do not authenticate their own source code.
Updating the pins requires independent review of the full change and its
approval record. Editing an inline approval field cannot change the pins.

## Files

| Path | Purpose |
| --- | --- |
| `snapshot.json` | Fixed 50-language snapshot: stable `ML50-LNN` IDs, TIOBE rank/name, dialect, version, toolchain probe, source URL, captured-at, and issue #110–#159. |
| `capabilities.json` | Feature catalog, capability claims, and the evidence records that back claims. The checked-in catalog has no claims and no evidence. |
| `toolchain_observations.json` | Observed probe and native quickstart results on the capture host. Missing toolchains are `blocked`; they are never passes. |
| `capability_matrix.json` | Generated matrix. Do not edit by hand. |
| `CAPABILITY_DASHBOARD.md` | Generated public dashboard and full language list. Do not edit by hand. |
| `observations/tiobe-2026-12.json` | Unapproved December 2026 capture and its diff against the provisional August set. |
| `schemas/` | Draft-06 JSON Schemas for the snapshot, capability evidence, toolchain observations, and TIOBE observations. |
| `quickstarts/` | Native smoke programs for toolchains that are actually executable on the capture host. |

## Capability model

A cell is identified by `(language_id, direction, feature)`.

Directions:

- `source_to_model` — source language → ML50 shared model.
- `model_to_source` — ML50 shared model → executable source language.

Features currently registered:

- `subset.integer_arithmetic`
- `subset.control_flow`

Evidence kinds and their meaning:

| Kind | Meaning |
| --- | --- |
| `parsed` | The source was accepted by an ML50 adapter into the shared surface. |
| `typed` | The adapter checked the declared types/contracts for the subset. |
| `executed` | The adapter executed a fixture and observed results (native differential may be separate). |
| `proved` | A kernel-checked, `sorry`-free Lean theorem with recorded axioms covers the claim. |
| `translated` | The shared model was emitted to source and round-tripped through the native runtime. |
| `unknown` | Determination is missing. Never success. |
| `unsupported` | Known outside the representable subset. Never success. |
| `blocked` | A prerequisite (adapter, toolchain, approval) is missing. Never success. |

**Success rule.** A claim is accepted only when all of the following hold:

1. The claim kind is one of `parsed`, `typed`, `executed`, `proved`, or
   `translated`.
2. The claim status is `passed`.
3. A matching evidence record exists with the same language, direction,
   feature, and kind.
4. The evidence record includes a command, tool version, commit, capture time,
   boundary statement, assumptions, TCB, and an artifact whose SHA-256 matches
   the checked-in file.
5. The language's toolchain is observed as `available` and compatible.
6. For `proved`, the proof record declares `kernel_checked: true`,
   `sorry_free: true`, and its axiom list.

Unsupported, unknown, and blocked kinds are rejected before a cell can become
successful. Native quickstart success is **not** evidence for any of the five
success kinds.

## Toolchains: real vs blocked

These results were observed on the capture host on 2026-12-13. A toolchain is
"real" only if its declared probe exited 0 and its observed version met the
declared minimum.

| ML50 ID | Language | Toolchain | Observed | Quickstart |
| --- | --- | --- | --- | --- |
| ML50-L02 | C | GCC | 16.1.0 | passed |
| ML50-L03 | C++ | G++ | 16.1.0 | passed |
| ML50-L04 | Java | OpenJDK javac | 21.0.12.1 | passed |
| ML50-L05 | C# | .NET SDK | 8.0.424 | not configured |
| ML50-L06 | JavaScript | Node.js | 24.18.0 | passed |
| ML50-L10 | Rust | rustc | 1.96.1 | passed |
| ML50-L15 | Fortran | GFortran | 16.1.0 | passed |
| ML50-L16 | Ruby | CRuby | 4.0.10 | passed |
| ML50-L42 | VBScript | Windows Script Host | 10.8.16384 | passed |

C# has a compatible compiler toolchain but no checked-in single-file
quickstart; it is reported as `available` / `not_configured`, not as a pass.

PowerShell is the only version-mismatch case: the host has Windows PowerShell
5.1, below the declared minimum 7.4, so it is `version_mismatch` and its
quickstart is blocked.

The remaining 40 languages have no compatible observed toolchain on this host.
They are `blocked` with a machine-readable reason. This includes Python and
Perl, which are present only inside WSL and were not exposed as compatible
host probes; no WSL execution is claimed.

A native quickstart proves only that the host can compile/run a small program.
It does **not** prove any source→model or model→source capability. That is why
the capability matrix remains at 0/200 even with 8 passing quickstarts.

## Commands

Run from the repository root with Ruby 3.4:

```bash
ruby tools/ml50.rb validate
ruby tools/ml50.rb check
ruby tools/ml50.rb list
ruby tools/ml50.rb matrix
ruby tools/ml50.rb dashboard
ruby tools/ml50.rb dashboard --write
ruby tools/ml50.rb matrix --write
ruby tools/ml50.rb probe --write
ruby tools/ml50.rb probe --no-quickstart --write
```

`validate` and `check` fail closed on:

- a missing/extra language, duplicate ID/rank/name/issue, or rank gap;
- a row month that differs from the source month;
- an August snapshot marked confirmed as the December target;
- an unapproved or orphan substitution;
- a capability claim without matching evidence;
- an unsupported/unknown/blocked kind promoted to success;
- a success claim for a language whose toolchain is not observed as available;
- an artifact digest mismatch or missing artifact;
- a quickstart marked passed without a probe, matching stdout, and a detected
  negative control;
- a stale generated matrix or dashboard.

`check` also verifies that `capability_matrix.json` and
`CAPABILITY_DASHBOARD.md` exactly match the generator output.

`probe --strict` exits non-zero when any language lacks a passing native
quickstart. It is expected to fail on this host because 42 languages do not
pass; the normal `probe` command reports that state without pretending it is a
success.

## Quickstart negative control

Every checked-in quickstart declares a deliberately wrong `expected_stdout` in
`negative_control`. The runner executes the same program twice: once with the
real expectation and once with the wrong one. A passing quickstart requires
the wrong expectation to be **detected** (the observed output must differ).
This is an executable negative test of the harness, not a language
counterexample. Language-level counterexamples remain part of the individual
language issues.

## Regeneration

```bash
ruby tools/ml50.rb probe --write
ruby tools/ml50.rb matrix --write
ruby tools/ml50.rb dashboard --write
ruby tools/ml50.rb check
```

The observation file contains the capture host and timestamp. Regenerating it
on a different host is expected to change the toolchain/quickstart statuses and
therefore the matrix and dashboard. Do not edit those generated files to make a
different host look better.

## Tests

```bash
ruby -w test/ml50_snapshot_test.rb
ruby -w test/ml50_capability_test.rb
ruby -w test/ml50_toolchain_test.rb
ruby -w test/ml50_cli_test.rb
```

Negative fixtures live in `test/fixtures/ml50/`:

- `snapshot_mutations.json` — duplicate ID/issue/name, rank gap, month
  mismatch, missing dialect, confirmed August, unapproved/approved/orphan
  substitution, and December application/month mismatch.
- `capability_mutations.json` — valid evidence-backed claim, proved overclaim
  without evidence, unknown kind promoted to success, and a claim for a
  blocked toolchain.
- `evidence/` — a reproducible parsed-trace fixture and its producer. The
  positive capability test is explicitly a fixture test; `capabilities.json`
  contains no claim derived from it.

The tests do not perform network I/O and do not treat a skipped/unknown result
as a pass.

## Explicit gaps

1. **All 200 capability cells are blocked.** No ML50 adapter, shared IR, Lean
   proof, or model-to-source emitter is part of #86/#109.
2. **The 2026-12 snapshot is not applied.** The live capture is recorded but
   unapproved; seven new language issues and seven substitutions need Epic
   approval.
3. **41 languages have no compatible observed toolchain.** 40 are missing and
   PowerShell is below its minimum version. They are reported as blocked.
4. **C# has a toolchain but no quickstart.** Its quickstart is
   `not_configured`, not a pass.
5. **Quickstarts are native smoke tests only.** They do not establish
   translation, typing, execution through an adapter, or semantic preservation.
6. **No clean-checkout evidence is claimed here.** The commands in
   `VERIFICATION.md` were run in this worktree; the parent session binds
   clean-checkout/CI evidence and the assurance artifacts.
