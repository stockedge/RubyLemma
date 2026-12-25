# ML50 foundation verification record

This is a local worktree record for #86 and #109. It is **not** a clean-checkout
or CI attestation; the parent session binds clean-checkout, CI, and assurance
evidence. No skipped, unknown, or blocked result is reported as a pass.

## Context

| Item | Value |
| --- | --- |
| Base main commit | `3e25f99bb56e35cf7dff8778cd9be73f7656d5d3` |
| Branch | `agent/ml50-catalog` |
| Worktree | `agent-ml50-catalog` (local git worktree) |
| Ruby | `ruby 3.4.13 (2026-11-19 revision 48857d6f2e) +PRISM [x64-mingw-ucrt]` |
| Ruby binary | `C:\Ruby34-x64\bin\ruby.exe` |
| Platform | `x64-mingw-ucrt` (Windows) |
| Date | 2026-12-13 |
| Network use | One manual TIOBE capture. The tests perform no network I/O. |

The worktree was not a clean checkout when these commands ran. The parent must
rerun the same commands on a clean checkout and bind the resulting evidence.

## Commands and observed results

### 1. Catalog validation

```text
$ C:\Ruby34-x64\bin\ruby.exe -w tools/ml50.rb check
ml50: valid snapshot=tiobe-2026-08-provisional status=provisional languages=50 capability_cells=200 success=0 blocked_or_unknown=200
```

This validates the snapshot schema and semantics, the substitution rules, the
December observation, all 50 toolchain observations, the capability evidence
rules, and exact equality of the checked-in generated matrix and dashboard.

### 2. Snapshot and substitution tests

```text
$ C:\Ruby34-x64\bin\ruby.exe -w test/ml50_snapshot_test.rb
Run options: --seed 21587
# Running:
.................
Finished in 0.507956s, ...
17 runs, 563 assertions, 0 failures, 0 errors, 0 skips
```

Covers: 50 unique IDs/ranks/names/issues, stable `ML50-LNN` ID set, issue
#110–#159 coverage, missing schema fields, duplicate ID/issue/name, rank gap,
month mismatch, confirmed-August rejection, unapproved substitution rejection,
approved substitution acceptance, orphan substitution rejection, December
capture status, December application rejection, and a recomputed December diff.

### 3. Capability and evidence tests

```text
$ C:\Ruby34-x64\bin\ruby.exe -w test/ml50_capability_test.rb
Run options: --seed 49331
# Running:
.................
Finished in 0.827871s, ...
17 runs, 511 assertions, 0 failures, 0 errors, 0 skips
```

Covers: 200-cell matrix shape, 0 successes, checked-in matrix equality, a valid
evidence-backed claim promoting exactly one cell, reproducible evidence
fixture, proved overclaim without evidence, unknown kind as success, blocked
toolchain claim, missing observations fail closed, duplicate claim, wrong
evidence kind, stale/missing artifact, schema enum rejection, fake available
toolchain, quickstart pass without toolchain, and stdout mismatch.

### 4. Toolchain and quickstart tests

```text
$ C:\Ruby34-x64\bin\ruby.exe -w test/ml50_toolchain_test.rb
Run options: --seed 21849
# Running:
.........
Finished in 1.076317s, ...
9 runs, 101 assertions, 0 failures, 0 errors, 0 skips
```

Covers: exactly 50 observations, 9 available / 1 version mismatch / 40 blocked,
8 passing native quickstarts, C# present but `not_configured`, no blocked
language with a quickstart pass, a real Ruby quickstart with a detected negative
control, missing command fails closed, version mismatch fails closed, and a
missing quickstart is not reported as passed.

### 5. CLI tests

```text
$ C:\Ruby34-x64\bin\ruby.exe -w test/ml50_cli_test.rb
Run options: --seed 11998
# Running:
.....
Finished in 9.721813s, ...
5 runs, 37 assertions, 0 failures, 0 errors, 0 skips
```

Covers: `validate`/`check` success, `list --json` with 50 rows, dashboard JSON
with the provisional snapshot and unapproved December diff, stale generated
matrix rejection, and CLI rejection of duplicate IDs from a temporary root.

### 6. Toolchain probe and quickstarts

```text
$ C:\Ruby34-x64\bin\ruby.exe tools/ml50.rb probe --write
ml50: wrote rails_formal/ml50/toolchain_observations.json
ml50: probe available=9 version_mismatch=1 blocked=40
ml50: quickstarts {"blocked" => 41, "passed" => 8, "not_configured" => 1}
```

Each passing quickstart executes a checked-in source program twice: once with
the declared `ML50_OK` expectation and once with a deliberately wrong
expectation. The wrong expectation must be detected. The C# toolchain is
present but has no checked-in quickstart, so it is `not_configured`, not passed.

Real toolchains with passing quickstarts:

| ML50 ID | Language | Observed version | Command family |
| --- | --- | --- | --- |
| ML50-L02 | C | GCC 16.1.0 | `gcc -std=c17` + run |
| ML50-L03 | C++ | G++ 16.1.0 | `g++ -std=c++20` + run |
| ML50-L04 | Java | OpenJDK javac 21.0.12.1 | `javac` + `java` |
| ML50-L06 | JavaScript | Node.js 24.18.0 | `node` |
| ML50-L10 | Rust | rustc 1.96.1 | `rustc --edition 2021` + run |
| ML50-L15 | Fortran | GFortran 16.1.0 | `gfortran -std=f2018` + run |
| ML50-L16 | Ruby | CRuby 4.0.10 | `ruby` |
| ML50-L42 | VBScript | Windows Script Host 10.8.16384 | `cscript` |

Available but not quickstarted:

- ML50-L05 C# / .NET SDK 8.0.424 — `not_configured`.

Version mismatch and therefore blocked:

- ML50-L39 PowerShell — observed 5.1.26100 is below the declared minimum
  7.4.0.

The other 40 languages had no successfully probing executable on this host and
are `blocked`.

### 7. Regeneration check

After `probe --write` and regeneration:

```text
$ C:\Ruby34-x64\bin\ruby.exe tools/ml50.rb matrix --write
$ C:\Ruby34-x64\bin\ruby.exe tools/ml50.rb dashboard --write
$ C:\Ruby34-x64\bin\ruby.exe -w tools/ml50.rb check
ml50: valid snapshot=tiobe-2026-08-provisional status=provisional languages=50 capability_cells=200 success=0 blocked_or_unknown=200
```

## Input and generated artifact digests

SHA-256, computed after the probe, matrix, and dashboard were regenerated:

| Artifact | SHA-256 |
| --- | --- |
| `rails_formal/ml50/snapshot.json` | `0ebaea22bbd0cc5cca399fb6dcfc10e7950b98883fb1dba6c8b692d9c7dde1c5` |
| `rails_formal/ml50/capabilities.json` | `bda00791fd97aa6668898ab4e701560ae166271e3bf6b188cdaadc88cd628a5e` |
| `rails_formal/ml50/toolchain_observations.json` | `8561282cebb20746c02b39dce3c1e81452f6577aba7f997180f706e9d503116d` |
| `rails_formal/ml50/capability_matrix.json` | `56ea36d49dcf63b539ef87a66ca53d08425e45786784006b61bf41666cd5d582` |
| `rails_formal/ml50/CAPABILITY_DASHBOARD.md` | `6de5826ee5ed730b24e9f1f7f79a9281c04fb43b14c24fedf10aa53cf5788fd1` |
| `rails_formal/ml50/observations/tiobe-2026-12.json` | `db74221b11101151ad884b7f59f99249d8d9bf400218197238b5150cf9152072` |

The toolchain observation capture time is `2026-12-13T03:02:33Z`.

## Source provenance

- The 2026-08 list is the child-issue table registered in Epic #85. It was not
  independently re-fetched; `snapshot.json` says so in `capture_method`.
- The live 2026-12 page was fetched once on 2026-12-13:
  HTTP 200, 135964 bytes, SHA-256
  `6e704294a842f92b1c4053dd54d89451ba3b6faa494d2036a22b74c471c32bb9`.
  The raw HTML is not committed; the extracted top 50, ratings, hash, and byte
  count are committed in `observations/tiobe-2026-12.json`.
- The December observation is `unapproved` and `applied: false`. Its seven
  additions and seven drops do not alter the active snapshot.

## Criterion mapping

### #86 / ML50-01

| Individual acceptance item | Local status |
| --- | --- |
| 50 unique IDs, ranks, dialects, versions, toolchains, sources, capture time schema-validated | Implemented and tested. |
| Reject duplicate, gap, month mismatch, unapproved substitution | Implemented and tested. |
| Record capability by direction, feature, evidence kind; unsupported not success | Implemented: 200 cells, all blocked, 0 success; negative tests cover promotion. |
| Common close gate: commit/commands/tool versions/seed/input and artifact hashes/logs/criterion IDs | Partially recorded here. No seed is used. This is a worktree record, not a clean-checkout attestation. Parent binds the assurance evidence. |
| Clean checkout positive/negative/regression | **Gap.** Only this worktree was run. Parent must rerun on a clean checkout. |
| Unproved boundaries/assumptions/TCB/out-of-scope machine-readable | Capability evidence schema requires `boundary`, `assumptions`, and `tcb`; the active catalog has no claims. Snapshot and README record the 2026-12/2026-08 boundary. |
| No weakening of existing issue conditions | No existing issue or assurance file was edited. |

### #109 / ML50-24

| Individual acceptance item | Local status |
| --- | --- |
| Executable quickstart and counterexample example per language in CI | Partial. Eight native quickstarts execute locally with a wrong-expectation negative control; 41 languages are blocked and C# is `not_configured`. CI wiring and per-language counterexamples remain with the parent/language issues. |
| Capability matrix generated from evidence; no manual promotion | Implemented. `capability_matrix.json` is generated and exact-match checked. |
| Publish unsupported/blocked | Implemented in the generated dashboard, language list, JSON matrix, and README. |
| Aggregate 50-language completion in the Epic | Not edited (issues are out of scope for this worktree). The dashboard provides the aggregate; the Epic update is a parent action. |

## Explicit gaps

1. No ML50 adapter, shared IR, Lean proof, or model-to-source emitter was
   implemented. All 200 capability cells are blocked.
2. The live 2026-12 snapshot is unapproved. Seven new language issues and
   seven substitutions require Epic approval.
3. 41 languages have no compatible toolchain on the capture host (40 missing,
   1 version mismatch).
4. C# has a real toolchain but no checked quickstart.
5. Native quickstarts do not prove translation or semantic preservation.
6. No clean-checkout or CI evidence is claimed by this worktree.
7. The positive evidence claim used in tests is a fixture; the checked-in
   `capabilities.json` has no claims.
