# ML50 Language Adapter SDK (#89)

Status: implemented foundation for the versioned parse/typecheck/lower/emit/execute/diagnostics
contract. This document describes what the code does and, equally important, what it does **not**
claim. The executable source of truth is `lib/ml50/sdk/`; execution evidence is produced by
`ruby tools/ml50_adapter_sdk.rb selftest`.

Criterion IDs: `ML50-04-SCHEMA`, `ML50-04-FAILCLOSED`, `ML50-04-CLI`, `ML50-04-SANDBOX`,
`ML50-04-NEGATIVE`, `ML50-04-DOCS`.

## Executed adapters

The table below records what was actually run in this workspace. "Available" in
`capabilities` is only a runtime-detection result; the selftest is the execution claim.

| Language | Adapter | Toolchain used | Status | What it does |
| --- | --- | --- | --- | --- |
| Ruby | `adapters/ml50/ruby/adapter.rb` | Ruby 4.0.10, Prism 1.8.2 | executed | Prism AST subset, typed IR, LIR interpreter, emitter |
| Python | `adapters/ml50/python/adapter.py` | CPython 3.12.10, stdlib `ast` | executed | `ast` subset, typed IR, LIR interpreter, emitter |
| TypeScript | `adapters/ml50/typescript/adapter.js` | Node 24.18.0 | executed | checked-in subset lexer/parser, typed IR, LIR interpreter, emitter |
| Go | `adapters/ml50/go/adapter.go` | Go 1.22.12 on Linux | executed | `go/parser`, `go/types`, typed IR, LIR interpreter and emitter |
| Rust | `adapters/ml50/rust/adapter.rb` | local `rustc` (`ML50_RUSTC`/PATH) | detection-gated; real `--emit=mir` and native binary | `rust-mir-int64/1` `fn eval` subset, MIR cross-check, typed IR, LIR, emitter |
| Kotlin | `adapters/ml50/kotlin/adapter.rb` | local `kotlinc` (`ML50_KOTLINC`/PATH) | detection-gated; blocked without `kotlinc` | `kotlin-jvm-subset/1` `fun eval` subset, class-file descriptor/digest, JVM execution |

The Rust adapter invokes the local `rustc --emit=mir` on each request, parses the
MIR function body, cross-checks MIR return type, local debug names/types, constants
and operators against the source IR, and runs a native binary compiled by the same
`rustc`. It records the MIR digest in `artifacts.mir`. The Kotlin adapter invokes
the local `kotlinc`, reads the compiled `.class` method descriptor and digests,
and runs the compiled JVM jar. If `kotlinc` is missing, the standard registry marks
`kotlin` as `blocked` (exit 5) and never treats it as executed. Capabilities are
detection results; only the public CLI tests/selftest record actual execution.

TypeScript is parsed by a checked-in Node subset parser. **No `tsc` typechecker is installed or
claimed.** All four adapters execute their own LIR interpreter; this is **not** a claim that the
result equals native Ruby, CPython, or Node execution. Native differential/oracle work belongs to
ML50-06.

The Ruby, Python and TypeScript adapters support a small expression language:

- local bindings (`x = 1`, `x: int = 1`, `let x: number = 1`), integer/string/boolean literals;
- arithmetic `+ - * / %` on integers, comparisons `< <= > >= == !=` on same-typed values;
- a final expression (or the last assignment) is the program result.

Functions, classes, imports, I/O, exceptions, blocks, modules, async, objects, floats, arrays,
and effects are unsupported and fail with `E_UNSUPPORTED_SYNTAX` (exit 4), never as success.
A type error fails with `E_TYPE_MISMATCH` (exit 2). Division/modulo use floor semantics in all
three adapters; this is a subset convention, not a claim about native `/` in each language.

## CLI contract

Host CLI: `ruby tools/ml50_adapter_sdk.rb`.

```text
capabilities                       detect runtimes; show available/blocked adapters
run --language LANG --source PATH [--stage STAGE] [--timeout-ms N] [--out PATH]
validate --response PATH [--request PATH]
selftest [--out-dir PATH] [--timeout-ms N]
version
```

`run` uses the same flags and result envelope for Ruby, Python, TypeScript, Go,
Rust, and Kotlin. Go requires a local toolchain >= 1.22. Set `ML50_GO` to its
executable if necessary. Rust requires `rustc` on PATH or `ML50_RUSTC`; Kotlin
requires `kotlinc` on PATH or `ML50_KOTLINC` (a missing configured path is
reported as `blocked`, never as success).
The host compiles the checked-in adapter in the per-run directory with module downloads
disabled. Compilation and execution share the timeout. Allow for a cold compiler cache.

```sh
ruby tools/ml50_adapter_sdk.rb run --language go --source test/fixtures/ml50/positive/arith.go --stage all --timeout-ms 120000
ruby test/ml50_go_test.rb --seed 89
```

The `go-int64/1` profile accepts a complete file in package `fixture` containing only
`func Eval() int64`, local `var name int64 = expression` declarations, and one final
return. Expressions support integer literals, variables, parentheses, addition,
subtraction and multiplication. Go type checking rejects overflowing constants.
Runtime operations wrap at 64 bits. Comments, imports, calls and control flow
are outside this profile. The adapter emits source from the LIR. Only the test
suite compiles fixed input programs and their emitted counterparts for native comparison.

Exit codes:

| Code | Outcome |
| --- | --- |
| 0 | `ok` |
| 2 | `rejected` / `config_error` / `invalid_response` |
| 3 | `unsupported_version` |
| 4 | `unsupported` language construct |
| 5 | `blocked` adapter |
| 65 | `protocol_error` (missing, empty, or partial JSON output) |
| 70 | `crash` |
| 124 | `timeout` |

`timeout` is a separate outcome. The result has `success: false`, `failure: false`, and
`timed_out: true`; it is never folded into either a normal failure or a success. `rejected`,
`unsupported`, and `blocked` are likewise not successes. `failure` is true only for infrastructure
or contract failures (`crash`, `protocol_error`, `invalid_response`, `unsupported_version`,
`config_error`).

Adapter subprocess contract (all adapters):

```text
ADAPTER --protocol-version 1 --request REQ.json --response RES.json
```

- The host passes an argv array to `Process.spawn`; no shell is involved.
- Requests and responses are UTF-8 JSON files. Adapters write a complete response and choose an
  exit code that matches the response status: `ok` 0, `rejected` 2, `unsupported` 4,
  `blocked` 5, unknown schema/protocol version 3, internal crash 70.
- An adapter that receives another language's request rejects it with `E_ADAPTER_MISROUTING`
  (defense in depth; the host also preflights the source extension and adapter identity).

## Versioned schema

Current versions are constants in `lib/ml50/sdk/version.rb`:

- IR/envelope: `ml50.ir/1`
- request: `ml50.adapter-request/1`
- lowered IR: `ml50.lir/1`
- protocol: `1`
- node hash recipe: `ml50.node/1`

Request:

```json
{
  "schema_version": "ml50.adapter-request/1",
  "protocol_version": 1,
  "request_id": "req-...",
  "language": "ruby",
  "adapter_id": "ml50-ruby",
  "source": {
    "name": "arith.rb",
    "text": "x = 2\n...",
    "content_sha256": "<sha256 of UTF-8 source bytes>",
    "byte_size": 28
  },
  "options": { "stage": "all", "max_steps": 10000 }
}
```

Response (abridged; required fields are checked by `lib/ml50/sdk/schema.rb`):

```json
{
  "schema_version": "ml50.ir/1",
  "protocol_version": 1,
  "request_id": "req-...",
  "language": "ruby",
  "adapter": {
    "id": "ml50-ruby",
    "version": "1.0.0",
    "runtime": { "name": "ruby", "version": "4.0.10" }
  },
  "status": "ok",
  "stage": "all",
  "source": { "name": "arith.rb", "content_sha256": "...", "byte_size": 28 },
  "program": {
    "schema_version": "ml50.ir/1",
    "language": "ruby",
    "entry": "n9",
    "types": [
      { "id": "t_integer", "kind": "integer", "name": "Integer" }
    ],
    "symbols": [
      { "id": "s1", "name": "x", "kind": "local", "node_id": "n2",
        "type_id": "t_integer", "scope": "program" }
    ],
    "nodes": [
      {
        "id": "n2",
        "kind": "let",
        "span": {
          "start_line": 1, "start_column": 0, "start_byte": 0,
          "end_line": 1, "end_column": 5, "end_byte": 5,
          "source_sha256": "..."
        },
        "type": { "id": "t_integer" },
        "symbol": { "id": "s1", "role": "definition" },
        "children": ["n1"],
        "name": "x",
        "content_hash": "<64 hex>"
      }
    ],
    "result_type": "t_integer",
    "lowered": { "schema_version": "ml50.lir/1", "instructions": [] }
  },
  "artifacts": {
    "emitted": { "language": "ruby", "text": "...", "sha256": "..." }
  },
  "execution": { "status": "ok", "value": 7, "value_kind": "integer", "steps": 12 },
  "diagnostics": []
}
```

Mandatory per-node fields: `id`, `kind`, `span`, `type`, `symbol`, `children`,
`content_hash`. The validator reports specifically:

| Code | Meaning |
| --- | --- |
| `E_MISSING_SPAN` | no span or an incomplete span |
| `E_MISSING_TYPE` | no type object/id |
| `E_MISSING_SYMBOL` | no symbol object/role, or definition/reference without an id |
| `E_MISSING_HASH` | no node hash (or no source/emitted hash) |
| `E_UNKNOWN_NODE` | node kind outside the versioned allow-list |
| `E_UNKNOWN_LIR_OP` | lowered instruction op outside the allow-list |
| `E_UNSUPPORTED_SCHEMA_VERSION` | response/request/program/LIR schema is not the pinned version |
| `E_UNSUPPORTED_PROTOCOL_VERSION` | protocol is not 1 |
| `E_UNRESOLVED_SYMBOL` | reference/definition does not resolve in `program.symbols` |
| `E_UNKNOWN_TYPE` | type id does not resolve, or an `ok` response claims `unknown` |
| `E_NODE_HASH_MISMATCH` | recomputed node hash differs |
| `E_SOURCE_HASH_MISMATCH` | source text/hash or request/response hashes disagree |
| `E_SPAN_HASH_MISMATCH` | span's `source_sha256` disagrees with the source hash |
| `E_ADAPTER_MISROUTING` | response/program/emitted language or adapter identity disagrees |
| `E_STAGE_MISMATCH` | response stage differs from the requested stage |
| `E_RESULT_TYPE_MISMATCH` | `program.result_type` differs from the entry node type |
| `E_MISSING_LOWERED` | lower/emit/execute/all stage without `program.lowered` |
| `E_MISSING_EMITTED` | emit/all stage without `artifacts.emitted` |
| `E_MISSING_EXECUTION` | execute/all stage without `execution` |
| `E_DIAGNOSTICS_REQUIRED` | reject/unsupported/blocked status without a diagnostic |
| `E_OK_WITH_ERROR` | `ok` status with an error diagnostic |

Spans are mandatory on every AST/IR node; adapter diagnostics about source constructs carry the
same span shape. Lines are 1-based; columns and byte offsets are 0-based UTF-8 byte positions.
`span.source_sha256` must equal `source.content_sha256`.

### Portable node hash recipe

The recipe is line-oriented so Ruby, Python, and JavaScript can reproduce it without a shared JSON
canonicaliser. SHA-256 over UTF-8 of:

```text
ml50.node/1
<id>
<kind>
<span.start_byte>
<span.end_byte>
<type.id>
<symbol.role>
<symbol.id or empty>
<children joined by ",">
<kind content>
```

Kind content:

- `literal:<value_kind>:<JSON scalar>` (e.g. `literal:integer:2`)
- `let:<name>`
- `binary:<operator>`
- `variable`
- `program`

The hash is computed after the symbol linkage is final (`let` nodes first get their symbol, then the
hash). Changing a value, operator, name, child list, span, type, or symbol without recomputing the
hash fails validation. Adapters implement this independently; the host recomputes it.

### Symbol and type resolution

- `program.symbols` entries name a definition node (`node_id`) and a type (`type_id`).
- A `variable` node must have `symbol.role: "reference"` and an id present in the symbol table.
- A `let` node carries `symbol.role: "definition"` and must be the symbol's `node_id`.
- The definition node type and symbol type must agree; references must use the symbol's type.
- Literals/operators use explicit `role: "none"` / `role: "operator"`; the field is never omitted.
- Every node must be reachable from `program.entry`; cycles, duplicate ids, and dangling children
  are rejected.
- `unknown` types are allowed structurally but an `ok` response may not claim one.

## Stages

`--stage` selects how far the adapter goes: `parse`, `typecheck`, `diagnostics`, `lower`, `emit`,
`execute`, or `all`. `diagnostics` returns the typed program and deterministic diagnostics without
lowering or execution; adapters always annotate every node with spans/types/symbols. Later-stage
artifacts (`program.lowered`, `artifacts.emitted`, `execution`) appear only when requested, and the
validator requires them for the corresponding stage. `ok` requires a typed program; rejected/
unsupported/blocked responses must not carry a program.

## Sandbox model

`lib/ml50/sdk/process_runner.rb` provides process isolation, not a security boundary:

- argv arrays only, never a shell command string; a test passes `;`, `&`, `$()` and confirms they
  are literal arguments and create no files;
- scrubbed environment allow-list (`PATH`, Windows system variables, temp/home, `LANG`, `NO_COLOR`,
  `ML50_SANDBOX=1`) with `unsetenv_others: true`;
- fresh temporary working directory per run; request/response and logs are files there;
- stdout/stderr redirected to files, capped at 1 MiB each to avoid pipe deadlocks and unbounded
  evidence;
- wall-clock timeout kills the child; POSIX uses a process group, Windows kills the direct child
  (grandchildren are not guaranteed to be killed);
- missing executable is a `config_error`, non-zero exit without a response is `crash`, malformed
  or truncated response is `protocol_error`, and a timeout is its own `timeout` outcome.

There is no CPU/memory rlimit, filesystem namespace, seccomp, network isolation, or Windows
AppContainer/Job Object. Do not use this runner to contain untrusted code. Adapters are repository
code executed as the current user.

## Negative test matrix

`test/ml50_sdk_test.rb` and the selftest cover:

| Case | Expected |
| --- | --- |
| unknown schema version | `unsupported_version`, exit 3, not success |
| unknown node kind | `invalid_response`, `E_UNKNOWN_NODE`, exit 2 |
| missing span / type / symbol / hash | matching `E_MISSING_*` diagnostic |
| tampered node hash | `E_NODE_HASH_MISMATCH` |
| source/span hash mismatch | `E_SOURCE_HASH_MISMATCH` / `E_SPAN_HASH_MISMATCH` |
| unresolved symbol / unknown type | `E_UNRESOLVED_SYMBOL` / `E_UNKNOWN_TYPE` |
| timeout | `timeout`, exit 124, `success=false`, `failure=false` |
| crash | `crash`, exit 70 |
| partial response | `protocol_error`, exit 65 |
| response language mismatch | `E_ADAPTER_MISROUTING` |
| source extension mismatch | preflight `E_SOURCE_LANGUAGE_MISMATCH`, no spawn |
| wrong-language request to a real adapter | adapter rejects with `E_ADAPTER_MISROUTING` |
| Go compiler missing or too old | `blocked`, exit 5, no adapter command |
| Rust/Kotlin toolchain missing (`ML50_RUSTC`/`ML50_KOTLINC` absent path) | `blocked`, exit 5, no adapter command; distinct from `fetch("unknown_lang") == nil` |
| Go outside the supported profile | `unsupported`, exit 4 for a valid but unsupported construct |
| Wrong semantic profile (`ML50::AdapterSDK`) | `ProfileMismatch` for cross-language or unknown profile |
| External temp consumer (SDK only) | Ruby/Python/Go/TS/Rust/Kotlin adapter files copied outside checkout; no Rails/LLM/GitHub reverse dependency loaded |
| Kotlin real execution when `kotlinc` is available | positive/branch/constant/rename mutations must pass with class-file digests; otherwise `blocked` is reported and is never counted as a pass |
| shell metacharacters | literal argv, no file creation |

Fixtures live under `test/fixtures/ml50/`:

- `positive/arith.{rb,py,ts,rs,kt}` and `positive/branch.{rb,py,ts,rs,kt}` — executed
  arithmetic and branch-predicate positives; Rust/Kotlin also prove constant and
  branch-operator mutations change spans, symbols, hashes, lowered IR, emitted/compiler
  digests, and native execution values;
- `negative/type_error.{rb,py,ts,rs,kt}`, `negative/unresolved.{rb,py,rs,kt}`,
  `negative/unsupported.rb`, `negative/hello.go`;
- `valid/one.json` — a checked-in valid response used by CLI validation tests;
- `invalid/*.json` — checked-in negative envelopes for unknown node/version and missing
  span/type/symbol/hash;
- `fake_adapter.rb` — one-mode protocol misbehaviour fixture used by the selftest only.

## Evidence and reproduction

```bash
ruby -w test/ml50_sdk_test.rb
ruby tools/ml50_adapter_sdk.rb capabilities
ruby tools/ml50_adapter_sdk.rb selftest --out-dir .ml50-evidence
```

The selftest writes `.ml50-evidence/evidence.json` plus per-case `request.json`, `response.json`,
`stdout.txt`, and `stderr.txt` under `.ml50-evidence/cases/<id>/`. The manifest records:

- base commit, dirty flag, SDK/IR/protocol versions, seed;
- detected toolchain commands and versions (Ruby, Python, Node, Go, and the explicit no-tsc note);
- per-case criterion IDs, expected/actual outcome, matched flag, exit code, success/failure/timeout,
  adapter status, argv, input/source SHA-256, request SHA-256, response SHA-256, stdout/stderr
  SHA-256, diagnostics, duration, and artifact directory;
- `summary.executed_languages` (only positives that returned `ok`), `blocked_languages`, and
  `all_matched`.

`all_matched` means every checked expectation matched; it does **not** turn unavailable runtimes
into executed adapters. Check `executed_languages` and `blocked_languages` explicitly.

## Boundaries / non-claims

- No native-runtime equivalence, semantic-preservation proof, or refinement theorem is added here.
  The existing Ruby/Rails assurance artifacts are untouched.
- No full Ruby/Python/TypeScript/Go parser or type system is claimed. The supported subset is
  explicitly listed above; everything else fails closed.
- TypeScript has no `tsc`; its static checks are the adapter's own subset checks.
- Go requires a writable build cache and the local Go standard library.
- No OS-level sandbox or untrusted-code containment is claimed.
- Cross-language arithmetic is only compared on the checked-in non-negative-integer fixtures.
  Division/modulo conventions are documented subset behavior.
## Local timeout scaling

Slow hosts can opt in to a bounded multiplier for implicit local execution
deadlines by setting `ML50_LOCAL_TIMEOUT_FACTOR` to an integer from `1` through
`10`. The default is `1`. It scales the AdapterSDK sandbox default of 10
seconds and the ML50 native batch default of 60 seconds. Native batch command
records include the actual per-command `timeout_ms` budget and the factor when
the multiplier is greater than one.

Explicit timeout arguments are used as supplied. This setting does not change
intentional timeout cases, evidence or pin checks, or other assurance gates.
The runner reads the setting for each operation and does not modify the process
environment.
