# lean-ruby: a Lean 4 → Ruby transpiler with a verified Core → Ruby AST pass

**Research prototype.** It turns a small first-order subset of Lean 4 into Ruby 3.2+ code and contains separate formal models for effects, Rails workflows, and a RubyCore integer bridge. Read the scope below before relying on any result:

- **Proved in Lean (zero `sorry`):** `compileProg` preserves successful evaluation from the hand-written Core model to the generated Ruby-AST model. Separate theorems cover arithmetic mappings, effect-IR behavior, and Rails workflow abstractions. The RubyCore bridge proves a restricted integer subset against the vendored `ruby-lean` semantics.
- **Tested only, not proved:** correspondence between Lean's own runtime, the hand-written evaluators, emitted Ruby/MRI, and Rails/ActiveRecord. Differential tests cover finite inputs and scenarios; they do not close these general model-to-runtime gaps.
- **Application theorems have explicit boundaries:** theorems in `Examples/*.lean`, `Rails/*.lean`, and `LeanRuby/Effect/*.lean` prove properties of their Lean models. They do not by themselves establish that arbitrary generated Ruby, Rails requests, SQL, or database behavior refines those models.

**Limits you will hit first:** no `Array`, `Char`, `UInt*`, `Float` or higher-order functions (unsupported constructs are meant to be rejected with an error, which tests probe but nothing proves); `Prop` invariants of structures are erased and **not enforced at the Ruby boundary** (`Fin` and `Subtype` are rejected for that reason); deep non-tail recursion is bounded by the Ruby stack and reported as `LeanRuntime::StackDepthError`; the resource limits of the generated code (`MAX_NAT_BITS`, `MAX_INPUT_SIZE`) are outside the proof.

**Rails verification is a bounded sample app.** `rails_example/` has a Rails 8.0 application, real routes/controllers, ActiveRecord-backed employee/request/audit tables, and a restricted RSpec-to-Quint scenario extractor. Extracted finite DSL scenarios are typechecked and tested by Quint, then replayed against Rails routing, the controller, and ActiveRecord in CI; CI also runs database-backed request tests on its Ruby matrix. Local verification depends on the Rails bundle, including the native `sqlite3` gem. This is not general Ruby/Rails verification: unsupported syntax is rejected, and the finite model does not represent arbitrary SQL, callbacks, jobs, concurrency, isolation levels, or external effects. SQLite tests do not establish PostgreSQL/MySQL row-lock behavior. Lean theorems prove abstract Lean transitions and effect contracts; they do not prove equivalence among RSpec, generated Quint, the Rails controller, SQL, or database behavior. The in-memory sample remains for focused edge-case tests.

No counts are written in this README, because they drift. [Reproduce them with commands](#how-to-see-the-numbers).

---

## Architecture

The repository also has a **Level 3 bridge** to `stockedge/ruby-lean`:
the official Prism desugarer produces its versioned RubyCore JSON, and ruby-lean
decodes that JSON into `RubyCore.Expr` or executes it on the CESK machine. This
path does not claim static compilation or a source-to-source correctness proof;
it deliberately uses ruby-lean's dynamic semantics for constructs outside the
verified pure importer. Its source snapshot is vendored under
`vendor/ruby-lean/` with branch and commit provenance recorded. Application
repositories and their source are not part of this package. The dynamic
compiler may use an independently maintained checkout selected with
`RUBY_LEAN_ROOT`.

The shared library also contains an experimental **Level 2 effect IR** at
`LeanRuby/Effect/IR.lean`: typed database, transaction, HTTP, clock, and job
requests; replaceable handlers; state and ordered traces; exception outcomes;
and a fuel-bounded interpreter. Core calls produced by the pure Level 1
RubyImport can now be embedded in this effect program; the bridge theorem proves
that such a call preserves Core's result and leaves the handler state and trace
unchanged. Tests compose an imported-style Core call with a transaction, and
cover failed effects with partial state changes and fuel exhaustion. This is
now connected to a restricted `import-ruby-effects` path for explicit
`LeanRuby::Effects.db_read` and `http_get` calls with matching RBS signatures.
That subset lowers to request programs and is executed under model handlers in
tests. Other effectful Ruby syntax remains unsupported, and no general
Ruby-to-Level-2 preservation theorem is claimed.

Build the vendored RubyCore executable first with
`(cd vendor/ruby-lean/ruby-lean && lake build rubycore)`. Then run a source file
or inspect the decoded Lean AST:

```bash
RUBY_BIN=/path/to/ruby-4.0 \
  ./scripts/compile_dynamic.sh Examples/rubycore_level3.rb

RUBY_BIN=/path/to/ruby-4.0 \
  ./scripts/compile_dynamic.sh --lean-term Examples/rubycore_level3.rb
```

The latter prints a Lean `RubyCore.Expr` term after the official decoder has
accepted it. The normal `import-ruby` path remains the typed Level 1 importer;
this bridge is Level 3 execution and does not imply that all Ruby syntax is
supported by ruby-lean.

To build the Lean semantic bridge and audit its arithmetic proofs against the
vendored `codex/lean-4.36.0` snapshot, run:

```bash
./scripts/build_ruby_lean_bridge.sh
```

The bridge is a normal Lake target. The script checks the vendored provenance,
builds the bridge, and runs smoke examples without editing `lakefile.toml`.
`scripts/verify_all.sh` always builds it. It is a separate target because the
vendored ruby-lean codebase has upstream Lean warnings that conflict with the
transpiler's `lake build --wfail` gate.
For all integer inputs, the bridge proves addition, subtraction, and
multiplication across Core evaluation, the compiled Ruby AST evaluator, and
RubyCore CESK execution. It also proves unary negation across all three layers,
and the nested expression `(-x) + y` for every integer pair, including the
CESK continuation that evaluates the receiver before outer dispatch. The
negation proof includes boot-heap lookup of `Integer#-@`, native builtin
selection, shadow and visibility guards, deferral checks, and the exact final
machine observation. CESK proves all nine ordered pairs of addition,
subtraction, and multiplication in the left-associated form `x op₁ y op₂ z`
for every integer triple. A generic two-send composition lemma handles any
pair of integer binary dispatches when their dispatch steps are supplied. At the
CESK boundary, an induction over continuation frames now proves termination
and the final result for every finite left-associated chain of integer
addition, subtraction, and multiplication. The bound is linear in the chain
length. At the
static boundary, a recursive expression language
of integer literals, negation, addition, subtraction, and multiplication is
proved to embed structurally into RubyCore syntax and to evaluate identically
in Core and the compiled Ruby AST for fuel at least the expression height.
RubyCore CESK has finite differential smoke coverage for representative mixed
trees, including all 27 three-operation left-associated sequences over that
operator set on fixed inputs and a five-operation mixed chain. The new
`intBinaryChain_three_semantics` theorem connects arbitrary-length CESK chains
to the static integer IR and generated Ruby evaluator for every finite
left-associated chain with literal right operands. At the CESK boundary,
`intNegChain_three_semantics` proves the three-layer result for arbitrary
finite nesting of integer unary negation over every integer input. The newer
`intExpr_three_semantics` theorem generalizes this to every finite closed tree
of integer literals, unary negation, addition, subtraction, and multiplication,
including arbitrarily mixed and nested operators. Its CESK fuel bound is
structural in the tree size. The
`integer_binary_right_pair_three_semantics` theorem also covers every pair of
supported operators in right-nested forms `x opOuter (y opInner z)`, for all
integer inputs. This result does not cover variables, method overrides, or
expression forms outside that closed integer language. Universal properties
include addition and multiplication commutativity and zero
identities for addition and subtraction. The smoke test compares all three
execution layers on positive, negative, zero, and large integer vectors, and
the axiom audit checks every bridge theorem against the standard allowlist.
These results do not establish equivalence for arbitrary Ruby programs.

To measure end-to-end decoder coverage for one or more files/directories, run
`scripts/rubycore_coverage.sh PATH [...]`. It reports accepted programs,
ruby-lean's explicit unsupported cases, parser/setup failures, and decoder or
engine errors separately. Unlike the upstream bootstraptest gate, it tests the
exact RubyCore JSON-to-Lean decoder path used above.

For a machine-readable per-file conversion-boundary report, use
`scripts/rubycore_coverage.sh --json PATH [...]`. Each file includes its category,
exit code, and the desugarer/decoder diagnostic. It requires CRuby 4.0 or newer
and checks that before scanning. Set `RUBYCORE_COVERAGE_JOBS=8` (or pass
`--jobs 8`) to run independent file decodes concurrently. Each file has a
120-second timeout by default; set `RUBYCORE_COVERAGE_TIMEOUT` or `--timeout`
to change it. Timed-out files count as decoder/engine errors. The command exits
nonzero when any file has a parse/setup or decoder/engine error; explicit
unsupported Ruby features are reported separately because they are known
coverage gaps. A Git repository directory is measured from its tracked Ruby
files; a non-repository directory is recursively scanned for Ruby files.
Multiple roots can be passed in one invocation. If roots overlap, a resolved
file path is counted once and attributed to the first root that includes it;
deleted files that remain in the Git index are skipped.
Use `--include-untracked` to add non-ignored untracked Ruby files from Git
repositories when measuring a working tree rather than only indexed sources.
For a detailed JSON inventory that omits accepted files, use `--failures-only`
without `--summary-only`; this report contains source paths and diagnostics, so
keep reports from private checkouts in private storage.
Add `--by-root` to report independent counts for each input directory. With
`--summary-only`, each entry includes only the root basename and aggregate
counts, so the report can be used to assess private checkouts without recording
absolute paths or per-file diagnostics. Add `--redact-root-labels` with
`--by-root` to replace even root basenames with `root-001`, `root-002`, and so
on when storing aggregate reports outside the private workspace.
For private source trees, add `--summary-only` to emit aggregate counts without
input roots, file paths, or per-file diagnostics in either text or JSON. Do not
persist detailed reports from private checkouts in a public repository.

```
Lean 4 Domain Logic + Proofs (Examples/*.lean)
   │
   ├─► Lean Kernel ── checks domain theorems (e.g. remainingLeave_le_total)       [proved, about the Lean code]
   │
   └─► Lean.Compiler.LCNF (Phase.mono)
          │
          ▼
     Frontend/*.lean ─ erases theorems & Prop args; lifts join points/lambdas      [trusted, tested]
          │
          ▼
     Core IR (CoreToRuby/Core.lean) ──[compileProg]──► RubyAST (CoreToRuby/RubyAST.lean)
                                          │            [proved: success direction, evalCore → evalRuby]
                        compileProg_sound │
                                          ▼
                                 Emit/*.lean (RubyPrinter)                          [trusted, tested]
                                          │
                                          ▼
                       rails_example/app/verified/*.rb (Ruby 3.2+)                  [generated; real-Ruby behavior is tested only]
                                          │
                                          ▼
                       Sample controllers / models (app/controllers, app/models)
```

**Verification scope:** the pure compiler arrow from `evalCore` to `evalRuby` is proved. The optional RubyCore integer bridge and the effect/Rails model theorems are independent proof tracks; none proves the full source-to-MRI or Rails-to-database pipeline. Remaining model-to-runtime gaps are covered by bounded tests.

---

## What is proved, what is trusted

### Mechanized proofs (`LeanRuby/CoreToRuby/Proofs.lean`)

All theorems under `LeanRuby.*` and `Examples.*` are checked by `test/verify_proofs.lean` to use no `sorry` and no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.

- **`compileExpr_sound` / `compileList_sound` / `compileCases_sound` / `compileProg_sound`**: if `evalCore prog (fuel + 1) [] (.call fn args) = .ok v`, then `evalRuby (compileProg prog) (fuel + 1) [] (.send fn (compileExprList args)) = .ok (compileVal v)`. Success direction only, same fuel. They are corollaries of one generic simulation theorem over the shared evaluator (`Simulation.eval_ok`); `compileSimulation` discharges its four obligations (literals, primitives via `compilePrim_sound`, constructor application, value observation).
- **`evalCore_fuel_mono`** / **`evalRuby_fuel_mono`**: a successful result is unchanged by additional fuel (both come from the generic `Semantics.eval_fuel_mono`).
- **`proof_erasure_unit`**: an erased proof term compiles to Ruby `nil`.
- **Arithmetic bridges** (`nat_sub_bridge`, `nat_div_bridge`, `nat_mod_bridge`, `nat_pow_bridge`, `nat_shr_bridge`, `nat_shl_bridge`, `int_ediv_bridge`, `int_emod_bridge`, `int_abs_bridge`, `int_toNat_bridge`): the Ruby formulas chosen by `compilePrimOp` equal Lean's operators on the integer model (saturating `Nat` subtraction, total division by zero, Euclidean `Int` division on top of Ruby's floor division, and so on).
- **`ruby_ok_does_not_imply_core_ok`**: the converse of `compileProg_sound` is *false* (ill-typed Core is rejected by `evalCore` but accepted by `evalRuby`).
- **`handwritten_natSub_expr_ruby_result_bounded`**: a toy witness on a hand-written Core expression, not on lowered example code.

### What the proof does not say

- `evalCore` is a hand-written model. No theorem relates it to Lean's own evaluation.
- `evalRuby` is a hand-written model. No theorem relates it to MRI (string encoding, stack depth, error behavior, ...).
- **`.error` results and ill-typed Core have no guarantee.** If the Ruby model returns `.ok`, nothing says that Core does too.
- **Core and the Ruby AST are one expression language and one evaluator skeleton, instantiated twice** (`Term`/`Semantics.eval`; `Expr = Term Lit PrimOp`, `RExpr = Term RLit RPrim`), so `compileProg` only re-labels literals and primitives. Both instances are written by the same author, and the skeleton (variables, `let`, constructors, `proj`, `cases`, calls) is *shared*, not independently specified for Ruby. The soundness theorem is evidence that the primitive formulas (`compilePrimOp`) are right and that value embedding and constructor matching commute; it says nothing about whether the shared skeleton matches Lean or Ruby. What remains duplicated is exactly what differs: `PrimOp`/`RPrim` with `evalPrim`/`evalRPrim`, and `Val`/`RVal` with their `view`.
- `Val.nat` and `Val.int` both map to `RVal.int` (the embedding is not injective, because Ruby has one `Integer` class); distinguishing them relies on static types and the runtime boundary guards.

### Trusted computing base

Lean's kernel and the three standard axioms; the Lean compiler's LCNF pipeline; `LeanRuby/Frontend/*` (`LCNF.Decl` → `Core.Prog`); `LeanRuby/Emit/*` (`RubyAST` → `.rb` text, including loop and trampoline lowering); the fidelity of `evalCore` and `evalRuby` to Lean and Ruby; the boundary guards in the generated `lean_runtime.rb`; and the Ruby interpreter.

The untrusted-but-tested parts are exercised by a differential oracle (`test/lean_oracle.lean` + `test/differential_test.rb`) that compares native Lean, `evalCore`, `evalRuby` and real Ruby on fixed vectors plus property trials, by adversarial boundary probes, and by `ruby -w` zero-warning checks. The optional RubyCore bridge is audited separately by `scripts/build_ruby_lean_bridge.sh` and is intentionally excluded from the default proof audit because it depends on a separate checkout. A passing run shows agreement on those inputs only.

### Supported subset & known limits

- **Supported** (the authoritative answer is what `lake exe lean_ruby report --module <M>` accepts): first-order pure functions over `Nat`, `Int`, `Bool`, `String`, `List`, `Option`, `Prod`, user `structure`/`inductive`, `match`, `let`, mutual/self recursion, and a fixed set of arithmetic, list and string primitives (the list lives in `Core.PrimOp`).
- **Not supported:** `Float`, `Char`, `UInt*`, `Array`, function-typed parameters, partial application, `opaque`/`partial`/`unsafe`/`axiom` definitions, `Fin`/`Subtype` (their range or predicate would be lost at the Ruby boundary), and any `extern` without a mapping in `Frontend/PrimMap.lean`. `report` lists declarations that were skipped instead of transpiled, and a call to one of them is an error.
- **`Prop` fields and invariants** (for example a `structure` with a proof field) are erased from the Ruby type. A Ruby caller can build a value that violates the invariant, and the generated code does not re-check it. Theorems that assume the invariant therefore hold only for values built through Lean. `report` and `transpile` warn about each such type.
- **Ruby recursion depth:** self-tail-recursive functions become `while true` loops, and cycles of tail calls (mutual recursion, join-point helpers) run on a trampoline, so both work at any depth. Non-tail recursion consumes Ruby stack; exported wrappers turn `SystemStackError` into `LeanRuntime::StackDepthError`. The `_guard_*!` input checks do not have this limit: a recursive type's guard recurses up to `MAX_BOUNDED_GUARD_DEPTH` (256) levels, then restarts on an explicit stack (`LeanRuntime.guard_adt!`), so a 100000-deep tree passes the boundary as a frozen deep copy. A cyclic `Array` input is rejected with `LeanRuntime::CircularInputError`. Only non-tail workers such as a recursive `tree_sum` still raise `StackDepthError`.
- **Resource use** is not modeled by `evalCore` or `evalRuby`. The generated Ruby adds boundary guards that the models do not have: `LeanRuntime.nat_pow` / `nat_shl` raise `NatLimitError` beyond `MAX_NAT_BITS` (2**24) result bits, and `str!` / `array!` reject inputs larger than `MAX_INPUT_SIZE` (2**24).
- **Ruby execution is not proved.** Everything about the behavior of the printed Ruby, including the guards, is covered by tests only.

---

## Lean ↔ Ruby Mapping

| Lean 4 | Generated Ruby 3.2+ | Notes |
|---|---|---|
| `Nat` | `Integer` | Checked at the module boundary (non-negative `Integer`) |
| `Nat` `a - b` | `[a - b, 0].max` | Saturates at `0` |
| `Nat` `a / b`, `a % b` | `LeanRuntime.nat_div`, `nat_mod` | Total at `b == 0` (`div` → `0`, `mod` → `a`) |
| `Nat` `^`, `<<`, `>>` | `LeanRuntime.nat_pow`, `nat_shl`, `>>` | `^` and `<<` raise `NatLimitError` beyond `MAX_NAT_BITS`; also covers `n / 2` lowered by Lean to `Nat.shiftRight n 1` |
| `Int` | `Integer` | Arbitrary precision in both languages; `.abs` (`natAbs`) & `[i, 0].max` (`toNat`) |
| `Int` `a / b`, `a % b` | `LeanRuntime.int_ediv`, `int_emod` | Lean's Euclidean semantics, not Ruby's floor semantics |
| `Bool` / `String` | `true`/`false` / `String` | Strings are expected to be valid UTF-8 |
| `List α` | `Array` | Loop-owned accumulators are extended in place instead of copied; inputs are never mutated or frozen |
| `Option α` | `LeanRuntime::Option::None` / `::Some` | `Data.define` tagged values |
| `Prod α β` | `LeanRuntime::Prod` | `Data.define(:fst, :snd)` |
| `structure` | `Data.define(:field1, ...)` | `Prop` fields omitted |
| `inductive` | Module of `Data.define` variants | Matched with `case ... in` |
| `theorem` / `Prop` | Erased | Not emitted; `lean_ruby report` lists what is exported |

---

## Ruby → Lean (`import-ruby`)

The other direction: take existing pure Ruby and generate Lean to prove properties about it, without rewriting the Ruby.

```bash
lake exe lean_ruby import-ruby --source import_examples/paid_leave.rb --rbs import_examples/paid_leave.rbs --out ImportedExamples/PaidLeave.lean
```

`scripts/parse_ruby.rb` parses the Ruby with Prism and the signatures with RBS (Ruby has no static types, so the RBS file is required). `LeanRuby/RubyImport/` types the result, lifts it to the same Core IR as the other direction, and prints Lean. Hand-written theorems live next to the generated file (`ImportedExamples/PaidLeaveProofs.lean`) and are re-checked by `lake build` whenever the Ruby changes.

**Accepted** (anything else is an error with `file:line:column`, never an approximation):
- one `module` of `def self.name` methods, or one `class` whose instance methods are chosen with `--methods a?,b` (the other members of the class, such as associations, scopes and callbacks, are ignored and never parsed);
- values: `Integer`, `bool`, `String`; Ruby `Date` values as exact AJD numerator/denominator pairs with ordered comparisons, `between?`, and integer day shifts (`+`, `-`, `tomorrow`, `yesterday`); symbol-union types (`type role = :admin | :operator`) as enums; classes of the RBS file as records; `T?` as `Option T`;
- expressions: locals, `if`/`elsif`/`unless`/`?:`, `case/when`, guard clauses (`return x if c`), `&&`, `||`, `!`, `+ - *`, comparisons, `==` on every supported type (enums and nullable values included), `abs`, `zero?`/`positive?`/`negative?`, `String#+`/`size`/`bytesize`, `[a, b].max`/`.min`, `[:a, :b].include?(x)`, `nil`, `nil?`, `present?`/`blank?` on records and nullable non-String values, `&.`, and Ruby's truthiness for nullable conditions;
- `/` and `%` by a **positive literal** only (Ruby floors, Lean's `/` is Euclidean; they agree only there, and a variable divisor raises `ZeroDivisionError` in Ruby where Lean returns 0);
- `Date`/`DateTime` ordered comparisons use exact AJD rational cross-products. Their Lean input representation is a numerator and denominator pair; Ruby-valid AJD denominators are positive, so theorems about chronological ordering state that validity condition explicitly. `Array[Date?].compact.sort` drops nils and uses a stable exact AJD ordering;
- calls between the imported methods (no recursion).

**Records are inputs.** An RBS class is a Lean `structure` whose fields are its `attr_reader`s and zero-argument methods (`def retired?: () -> bool`). Their values come from the database, an API or a feature flag, and the importer does not look inside: it verifies the decision as a function of them, for every possible value. This is what makes Pundit-style policies checkable: `card.patron_id == desk.id` and `member&.category == :senior` become statements about fields, and the theorems quantify over all of them. Members with unsupported types (`Array[T]`, relations) are dropped from the record and rejected only if the Ruby reads them. A relation or association is declared as `Array[Row]` and is an input list. Pure `rows.each { |row| ... }` and `rows.each_with_index { |row, index| ... }` blocks preserve Ruby’s receiver result; `rows.exists?`, `rows.exists?(id: x)`, `rows.where(id: x, owner: y)` and `rows.find_by(id: x)` are `any?`/`select`/`find` with field tests (the hash is accepted only there). `return v if x.nil?` narrows `x` to its non-nil type for the rest of the method. `Klass.new(a, b)` is imported only when the Ruby class source is present and its `initialize` directly assigns every RBS field exactly once from a required positional parameter; reordered assignments are mapped to the correct Lean fields. The implicit default initializer is accepted only for zero-field classes; transformed, inherited, optional, and keyword initialization is rejected unless represented by a supported direct initializer (`Shipment.new(parcel, carrier).eligible?`). Classes may be nested (`class Outer::Inner`, `--methods Outer::Inner:allowed?`; the Lean name is `Outer.Inner`). A class that overrides a method it does not import does not inherit the parent's version (nor the inherited methods that call it). What does not translate mechanically (a relation built by a query chain, keyword parameters, `rescue`, methods that take arguments and are not imported) has to be extracted into a pure method or declared as an input first.

**What is checked:**
- *Proved* (`LeanRuby/RubyImport/LiftProofs.lean`): the operator tables that choose Lean primitives and the ones that describe what Ruby does agree, and, if the import-time check passed, the Lean result and the Ruby reading's result correspond (`imported_sound`, a corollary of `compileProg_sound`).
- *Checked at import time*: the Lean reading compiles back to exactly the Ruby reading (translation validation).
- *Tested* (`test/import_ruby_test.rb`): the original Ruby run by MRI and the generated Lean run by Lean give identical results on random and boundary inputs.
- *Not proved*: that `RubySem` is what MRI does, and everything in `parse_ruby.rb` and the printer.

### Explicit Level 2 effect import

The separate `import-ruby-effects` command translates a small, explicit Ruby effect DSL into
`LeanRuby.Effect.Program`. The first supported requests are `LeanRuby::Effects.db_read` and
`LeanRuby::Effects.http_get`. A method may contain a straight-line sequence of these requests,
with no assignments, branches, or other statements. Earlier request results are discarded; the
final request result is returned and its type must match RBS (`db_read` returns `String?`,
`http_get` returns `String`). Each argument may be a `String` parameter or a string literal, and
every declared parameter must be used by some request. For example:

```ruby
module AccountEffects
  def self.balance(key)
    LeanRuby::Effects.db_read(key)
  end
end
```

```rbs
module AccountEffects
  def self.balance: (String key) -> String?
end
```

```sh
lake exe lean_ruby import-ruby-effects \
  --source account_effects.rb --rbs account_effects.rbs --out AccountEffects.lean
```

The generated value is an effect description; it does not perform Ruby IO. A replaceable
`LeanRuby.Effect.Handler` supplies the model or external adapter. The importer rejects other
calls, assignments, branches, classes, unused parameters, and mismatched signatures. This initial path has
runtime regression tests for generated requests and traces, but it does not yet prove equivalence
to an arbitrary Ruby method or to a production database/HTTP service.

### Unified 3-level compiler (`compile-ruby`), semantic bridges, and conversion reporting

`lake exe lean_ruby compile-ruby --level auto|1|2|3` provides the integrated Ruby → Lean entry point:
- **Level 1** (`import-ruby`): pure first-order Ruby with `.rbs` signatures → typed Lean + `CoreToRuby` sound compilation (`--level 1`, or tried first under `--level auto` when `--rbs` is supplied).
- **Level 2** (`import-ruby-effects`): explicit `LeanRuby::Effects` + transactional workflows (`LeanRuby.Effect.TransactionalHandler`, `Rails.EffectBridge`). `strictTransactionHandler` enforces single-transaction bounds and fails closed on unmodeled external effects (`httpGet`, `readClock`, `enqueueJob`) or out-of-transaction writes.
- **Level 3** (`import-ruby-dynamic`): dynamic Prism desugarer + `RubyCore` CESK execution via `vendor/ruby-lean` (tried automatically when Level 1/2 reject or `--rbs` is absent, requiring CRuby `>= 4.0`). Unsupported constructs fail closed (exit 3/4) rather than being approximated.

The **semantic bridge** (`RubyLeanBridge.lean` and `RubyLeanBridge/ScalarBool.lean`) extends the closed integer-tree equivalence (`intExpr_three_semantics`, `intBinaryChain_three_semantics`, `intNegChain_three_semantics`) with scalar booleans, comparisons, conditionals, `&&`/`||`/`!`, and pure-expression embedding (`bridgeTerm_three_semantics`, `embedPureCore?_three_semantics`), connecting Level 1 `CoreToRuby` guards (including Rails authorization/policy predicates) to `evalRuby` and `RubyCore` CESK execution.

**Machine-readable boundaries & conversion coverage:**
- `FORMAL_BOUNDARIES.json` records per-level supported subsets, fail-closed rejections, proved Lean modules/theorems, and unproved external boundaries.
- `./scripts/audit_proofs.sh` runs unified axiom and theorem audits across `LeanRuby.*`/`Rails.*`, `RubyLeanBridge*`, external OSEM `RubyCore` proofs, vendored `Books/Metatheory`, vendored `Books/TypeSoundness` (`--proofs-only`), and `rails_example/formal/refinement.json`.
- `./scripts/conversion_report.sh` scans Ruby repositories across Levels 1, 2, and 3 (plus optional `--with-type-soundness`). Confidential/customer repositories are strictly out-of-tree evaluation targets only and MUST NOT be committed to public compiler sources, fixtures, defaults, or public diagnostic outputs; assess private trees with `--summary-only --by-root --redact-root-labels --diagnostic-families --json`.

## Repository Layout

```text
LeanRuby/
  CoreToRuby/
    Syntax.lean          # Term Lit Prim: the one expression language Core and Ruby share; Program, Term.map
    Semantics.lean       # Semantics.eval: the one fuel-bounded evaluator skeleton (Lit/Prim/value are parameters)
    Simulation.lean      # Generic theorems: fuel monotonicity, simulation under a translation
    Core.lean            # Lean's Lit/PrimOp/Val and evalPrim; evalCore = Semantics.eval instance (model of Lean)
    RubyAST.lean         # Ruby's RLit/RPrim/RVal; RExpr = Term RLit RPrim with Ruby-named constructors
    RubySem.lean         # evalRPrim; evalRuby = Semantics.eval instance (model of Ruby)
    Compile.lean         # compileProg : Core.Prog -> RubyAST.RProgram (Program.map + compilePrimOp)
    Proofs.lean          # compilePrim_sound, arithmetic bridges, compileSimulation, soundness corollaries
  ProofAudit.lean        # Axiom allowlist shared by the transpiler report and test/verify_proofs.lean
  Effect/IR.lean        # Level 2 request/response runtime used by the restricted Ruby importer
  Frontend/              # Lean.Compiler.LCNF -> Core.Prog + theorem erasure (LCNFLower.lean re-exports all)
    Naming, TypeLower, PrimMap, Collect, AdtExtract, Lower, Transpile
  RubyImport/            # Ruby -> Lean: Surface, Rbs, ParsePrism, Lift (operator tables), Elaborate (typing + Core), LiftProofs, LeanPrinter, Import
  Emit/                  # RubyAST -> Ruby 3.2+ code + LeanRuntime emitter (RubyPrinter.lean re-exports all)
    Naming, Expr, Tail, Runtime, Adt, Program
    lean_runtime.rb      # the LeanRuntime source, embedded with include_str (edit this file, not Runtime.lean)
Examples/                # Example Lean domain logic (one file per generated Ruby module)
Rails/                   # Rails-specific Lean state/effect models and theorems (not Ruby exports)
import_examples/         # Ruby + RBS sources for `import-ruby`
ImportedExamples/        # Lean generated from them, plus hand-written proofs (*Proofs.lean)
rails_example/
  Gemfile               # Rails 8 + sqlite3 + rspec-rails sample dependencies
  config/               # minimal Rails application, routes and schema setup
  app/
    controllers/         # Rails HTTP endpoint sample
    models/              # in-memory and ActiveRecord sample models
    effects/              # allowlisted SQL notification effect capture
    verified/             # Generated Ruby (committed; regenerate with scripts/sync_verified.sh)
  test/
    rails_integration_test.rb
test/
  verify_proofs.lean     # Audits every theorem in the project against the axiom allowlist
  lean_oracle.lean       # Emits JSON vectors computed by native Lean, evalCore and evalRuby
  differential_test.rb   # Compares oracle vectors with real Ruby + boundary/property tests
scripts/
  sync_verified.sh       # Rebuilds Lean and regenerates rails_example/app/verified/*.rb
Main.lean                # `lean_ruby` CLI
CONTRIBUTING.md          # Setup, workflow, how to add an example or a primitive
```

### Rails request sample

```bash
cd rails_example
BUNDLE_GEMFILE=Gemfile bundle install
BUNDLE_GEMFILE=Gemfile bundle exec ruby test/active_record_request_test.rb
cd ..
QUINT_BIN=/path/to/quint ruby tools/verify_rails_effects.rb rails_example/spec/rails_leave_approval_spec.rb
```

The Rails effect report is a support-boundary report, not a claim that emitted SQL is proved
equivalent to the controller. `LeaveEffects` records reads by their table, allows only the listed
leave-table writes, and rejects writes outside a balanced transaction or any unrecognized SQL.
Its unit tests exercise that classifier and transaction contract with notification payloads; the
ActiveRecord integration test separately checks the sample against SQLite. Neither check proves
that the SQL trace is equivalent to the Lean model, and SQLite's write serialization does not
prove PostgreSQL/MySQL locking or isolation. Callbacks, arbitrary SQL, savepoints, network calls,
jobs, caches, wall clock and random values remain unsupported. The RSpec extractor rejects syntax
outside its literal scenario DSL.

---

## Quick Start

### Prerequisites

- [`elan`](https://github.com/leanprover/elan), the Lean toolchain manager. `lean-toolchain` pins Lean; elan downloads it on the first `lake` call:
  ```bash
  curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
  ```
- Ruby `>= 3.2` (`Data.define`, `case ... in`). `.ruby-version` names the version used for development.
- The [importer matrix](tools/toolchain_compatibility.json) targets CRuby 3.2, 3.3, 3.4 and 4.0.10 with Lean 4.36.0, Bundler 2.4.19 and Prism 1.9.0. Standalone importer tests use RBS 4.1.3 on 3.2 and 4.2.0 on later legs. The Rails sample retains RBS 4.1.3 on every leg. Earlier minors and 4.1 previews are outside this tested matrix.
- The Rails sample builds the locked sqlite3 2.6.0 gem from source on Windows and Ruby 4. Install a C compiler and build tools (RubyInstaller with Devkit on Windows). To link a local SQLite development package, set `BUNDLE_BUILD__SQLITE3=--enable-system-libraries` before the frozen bundle install. CI opens an in-memory database and executes a query on every Ruby leg.
- A UTF-8 locale (for example `LC_ALL=en_US.UTF-8` or `C.UTF-8`) when running `test/differential_test.rb`; under a plain `C` locale the oracle JSON cannot be parsed.

A clean `lake build` takes about a minute on a recent laptop (plus the one-time toolchain download).

### Without Lean

The generated Ruby is committed, so Ruby-only checks need no Lean installation:

```bash
ruby -w rails_example/test/rails_integration_test.rb
```

`test/differential_test.rb` needs Lean because it runs `lake exe lean_oracle`.

### Build & CLI Usage

```bash
lake build
lake exe lean_ruby report --module Examples.PaidLeave
lake exe lean_ruby emit-runtime --out ./lean_runtime.rb
lake exe lean_ruby transpile --module Examples.PaidLeave --ruby-module PaidLeave --out ./paid_leave.rb
```

CLI flags for `transpile`:
- `--module <Lean.Module>` (repeatable): Lean module(s) to transpile
- `--decl <Name>` (repeatable): restrict exported functions (default: all non-theorem definitions in the module)
- `--ruby-module <ModName>`: target Ruby module name (`Foo` or `Foo::Bar`)
- `--standalone`: inline `LeanRuntime` instead of `require_relative "lean_runtime"`
- `--no-guards`: omit boundary `LeanRuntime.*!` parameter checks

### Regenerate the committed Ruby

```bash
./scripts/sync_verified.sh
```

The output under `rails_example/app/verified/` is committed so that Ruby users do not need Lean, and CI regenerates it and fails on any difference. Always run the script and commit its output together with the Lean change.

### Run all checks

```bash
./scripts/verify_all.sh
```

This runs the CI verification gates supported by the local toolchain: Lean build and unified
6-domain proof/axiom audit (`./scripts/audit_proofs.sh`), generated artifact drift checks,
Level 1/2/3 `compile-ruby` and `RubyLeanBridge` differential tests, effect/Rails (`Rails.EffectBridge`)
checks, Quint scenario extraction and replay, Veil invariant/proof checks, ActiveRecord and Action Pack
requests, vendored `ruby-lean` `desugar-unit` / `difftest` pytest / `corpus/tier3` replay (these fail
the run when `ruby@4.0.5` or `uv` is missing), and the 3-level `conversion_report.sh` smoke check.
It uses a temporary `QUINT_HOME` by default; an existing local Veil cache is copied there to avoid
writing outside the checkout. Set `QUINT_HOME` to a writable existing cache to reuse it directly.
Set `VERIFY_RAILS_DB=0` only when you explicitly want to omit the real Rails database/RSpec gates.
Known gate excluded from the default pass (`audit_proofs.sh --comparator`): the vendored
`TypeSoundness` comparator. The three `validateD_safe*` theorems are accepted by LeanChecker, lean4lean
and nanoda, and their statements match the challenge. Lake's built-in Lean kernel replay and
`--paranoid` Lean replay reject the export with no message, and con-leche / con-ron decline
(`DJudge`) and are reported as rejections. The cause is in the comparator replay path, not diagnosed.

`audit_proofs.sh` also attempts a bounded fresh `leanchecker` replay of the
trusted checker module (`Books.TypeSoundness.Checker.Check.Check`). A full fresh
replay of `Soundness` replays the whole 1230-module book and exceeds the CI
budget, so the final-theorem module remains covered by the build and axiom
audit. Lean 4.36.0's `leanchecker` is known to segfault while reading some olean
import graphs, and its default mode does not re-check stored inductive metadata,
so the script uses `--fresh` and bounds the replay. A crash or timeout is
reported as `UNKNOWN` and is never counted as success. Set
`AUDIT_SKIP_KERNEL_REPLAY=1` to record the replay as `not_run`,
`LEANCHECKER_MODULE=Books.TypeSoundness.Soundness` to replay the full module
locally, or `LEANCHECKER_TIMEOUT_SECONDS` to change the bound.

### Issue closure and assurance

The repository tracks the roadmap issues with a fail-closed ledger instead of a
free-form checklist:

- [`rails_formal/assurance/issues.json`](rails_formal/assurance/issues.json) is
  the issue/criterion catalog;
- [`rails_formal/assurance/resolution.json`](rails_formal/assurance/resolution.json)
  binds each criterion to a concrete proof, test, model check, or explicit
  external boundary; and
- [`rails_formal/assurance/verification_plan.json`](rails_formal/assurance/verification_plan.json)
  records the risk-based portfolio for the sample application.

```bash
ruby tools/assurance.rb check --json /tmp/assurance.json --markdown /tmp/assurance.md
ruby tools/assurance.rb check --require-resolved   # release gate
ruby tools/verification_portfolio.rb plan \
  --input rails_formal/assurance/verification_plan.json --output /tmp/plan.json
ruby tools/spec_views.rb map --output /tmp/spec-map.json --markdown /tmp/spec-map.md
ruby tools/spec_views.rb graph --output /tmp/graph.json --mermaid /tmp/graph.mmd
```

`skipped`, `timeout`, `unknown`, `external`, and `not_run` never count as a
successful closure. See
[`rails_formal/assurance/README.md`](rails_formal/assurance/README.md) for the
status semantics and the supported review commands.

### How to see the numbers

```bash
lake env lean test/verify_proofs.lean      # audited theorem count
lake exe lean_oracle | ruby -rjson -e 'JSON.parse($stdin.read).each { |k, v| puts "#{k}: #{v.size}" }'   # vectors per example
ruby -w test/differential_test.rb          # last line: assertions, vectors, property trials
```

---

## Rails sample (`rails_example/`)

The original `rails_example/app/controllers` sample uses in-memory stores and a controller shim. The separate `rails_example/config/` app is a real Rails 8 API with ActiveRecord models and SQLite, used by the bounded Quint replay pipeline below. The SQLite app is an integration example, not a proof of production database isolation or a general Rails verification claim.

- The host app provides `ApplicationController#current_user` (it raises `NotImplementedError` until implemented). Every action requires authentication by default; opt out with `skip_before_action`.
- Leave is requested by its owner (`create`, which only records a pending request and returns `201`) and approved by someone else (`approve`, the only action that consumes days). Who may do what is decided by `Authorization.authorize_leave`, a Lean function with theorems (a member cannot approve, a manager cannot approve across departments, nobody approves their own request).
- A caller who may not view a resource gets `404`, the same as for a missing id, so ids cannot be enumerated; a visible but forbidden action gets `403`.
- `create` accepts an optional `idempotency_key`; a retry returns the same request, a retry with a different payload returns `409`.
- Ids and day counts go through `StrictNat` (digits only, at most `10**12`).
- Department names are normalized once at the input boundary by `DepartmentName.normalize` (NFKC, strip, case-fold) and then handled as the `DepartmentId` newtype in Lean, so `Authorization` compares ids only. The frontend erases the single-field newtype, so the generated Ruby API takes a plain `String`.
- The in-memory stores guard against double approval with a per-employee mutex. That holds in one process only; across processes use row locks or optimistic locking with a unique key.

---

### Replay a stateful Rails counterexample

From the repository root with the Rails dependencies installed, run a JSON action
array through SQLite and the independent Ruby model. Use `--itf trace.itf.json`
in place of `--sequence actions.json` for a Quint trace.

```sh
ruby rails_example/test/run_stateful_sequence.rb --sequence actions.json --total 4 --seed 42 --regression failure.json
ruby rails_example/test/run_stateful_sequence.rb --replay-regression failure.json --total 4 --seed 42
```

The first command exits nonzero on disagreement. It writes a regression only
when shrinking completes and the retained trace reproduces its observations.
Use a fresh output path for each run. The second command succeeds when that
failure recurs with matching inputs, reset state, results and signatures.
The digest detects accidental changes. It does not authenticate the producer.
Regenerate older artifacts that lack the digest from the original trace.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for setup, the generated-file workflow, and the files to touch when adding an example or a primitive.
# Verified Rails Scenarios with Quint

This repository includes a bounded end-to-end example that extracts a restricted subset of RSpec examples from a Ruby file, emits Quint, checks scenario traces and invariants with Quint's TypeScript simulator, then replays the operations against the sample Rails controller and ActiveRecord.

## Supported scenario DSL

The extractor uses Prism and accepts top-level `RSpec.describe` blocks containing direct `it` examples only. Each example declares `initial total:, request_days:`, then uses `create_request`, `approve actor_id, request_id`, and RSpec-style `expect(status|used).to eq(literal)` assertions. The finite actor set is owner ID 1, same-department manager ID 10, and same-department member ID 11. The model covers manager approval, same-department member denial with a read-only 403 path, creation/idempotent retry, and balance rejection. Other actors and unsupported matcher shapes are rejected with source locations. The finite request set has IDs 1 and 2 and positive integer day counts. Its Rails fixture fixes owner tenure at 12 months and leave policy at `(max_carryover: 5, min_tenure_months: 6, allow_negative: false)`. The Quint balance-only transition matches the Rails policy only under these fixed assumptions; other policy or tenure inputs must be added to the scenario/model before relying on their behavior. Numeric literals are bounded by the Rails `StrictNat::NAT_MAX` value (`10**12`), and the initial total and request size must be positive.

```ruby
RSpec.describe "Leave approval" do
  it "two requests compete for the remaining balance" do
    initial total: 2, request_days: 2
    approve 10, 1
    expect(status).to eq(200)
    expect(used).to eq(2)
    approve 10, 2
    expect(status).to eq(422)
    expect(used).to eq(2)
  end
end
```

## Run the pipeline

Install Prism and Quint 0.35.0, then run:

```sh
gem install prism --no-document
npm install --prefix /tmp/quint --no-save --no-package-lock @informalsystems/quint@0.35.0
BUNDLE_GEMFILE=rails_example/Gemfile bundle install
QUINT_BIN=/tmp/quint/node_modules/.bin/quint \
  bash tools/verify_rspec_quint.sh \
  rails_example/spec/leave_approval_spec.rb \
  "two requests compete for the remaining balance" \
  /tmp/leave-quint
```

For the Lean audit of the same scenario state transitions, run `bash tools/verify_rspec_quint_proofs.sh`; the script generates the proof projection and checks its invariants with Veil using the kernel-audited Lean embedding. Repeat with the scenario name `approval retry is idempotent`. The script extracts scenario JSON, emits and typechecks a Quint module, runs the scenario test, and replays the same operation sequence through the real Rails router, Rails controller, and ActiveRecord database. Runtime SQL is classified and compared in order with the model's expected effect trace; expected status and usage assertions are checked after each request. To replay a Quint ITF trace, run `ruby tools/replay_quint_trace.rb --trace TRACE.itf.json --total DAYS`.

CI installs Quint at a fixed version, runs the extracted scenarios, and simulates up to 1,000 traces of 30 steps while checking the generated model invariants. The nondeterministic `step` includes manager approvals/rejections, peer denials, and bounded idempotent request creation attempts; this explores the creation state alongside the deterministic RSpec scenarios. That is bounded simulation, not exhaustive model checking. A separate Veil CI job exhaustively checks a scalar Rails abstraction and audits its four Lean invariants with SMT trust disabled. The full RSpec-generated Quint model is checked by scenario tests, bounded simulation, and Rails replays. CI also derives a Lean proof projection from that model by removing only unbounded history/log instrumentation and the scenario runner declaration; Veil proves its five state invariants for symbolic `total >= 0` and `requestDays > 0`, which covers every positive numeric input accepted by the RSpec DSL, with SMT trust disabled. The complete history-bearing model still exceeds Veil/Lean lowering limits and cannot be exhaustively explored because those histories are unbounded. A Lean-generated oracle for the shared application state is compared against the source RSpec expectations for competing requests, manager retry, peer denial, idempotent creation, balance rejection, and create-then-approve. CI also exercises three ITF-to-Rails counterexample replays: a successful create/approval sequence, an over-balance create rejected with status 422, and a read-only unauthorized approval rejected with status 403. These use deliberately false probe invariants to force reachable traces; the expected violations are replay fixtures, not reported defects in the model. The replays check response status, usage and ordered SQL effects. `Rails/ApprovalWorld.lean` models shared balance and approved request IDs; `Rails/RequestCreation.lean` models pending request rows and idempotency keys; `Rails/ApplicationWorld.lean` connects those transitions. The proofs cover balance preservation, idempotent retries, duplicate-key payload conflicts, row insertion/rejection, and authorization denial while reusing `Authorization.authorizeLeave` and `PaidLeave.evaluateLeaveRequest`. `Rails/LeaveApproval.lean` retains the ordered request-level effect contract. The oracle comparison is finite regression evidence, not a proof that the RSpec-generated `.qnt` file is equivalent to the proof abstraction, Lean, or the Rails controller. Neither Quint nor Lean proves equivalence to ActiveRecord, emitted SQL, or database isolation behavior. The [Quint Lean/Veil status](VEIL_VALIDATION_STATUS.md) records the proof scope and remaining limits.

The Rails effect alphabet and representative create/approve/retry traces in `rails_example/app/effects/lean_contract.json` are evaluated from `Rails.LeaveApproval` by `test/rails_effect_oracle.lean`. CI checks that generated output matches the committed JSON. The RSpec-to-Quint scenario expectations and Rails replay both read this contract, so their tested traces are compared to the same Lean-defined functions; this still does not prove general equivalence for arbitrary Quint transitions or Rails requests.

The Quint model is intentionally finite. It contains one owner, one same-department manager, one same-department non-manager, two request IDs, a shared request-day amount per scenario, abstract request creation/idempotency, sequential approvals and a read-only authorization-denial path. It does not model Rails persistence, concurrent requests, full audit-log contents, arbitrary SQL, or arbitrary RSpec/Ruby syntax. Lean's `ApplicationWorld` combines pending request rows and idempotency keys with the shared approval balance; the model still abstracts the real database and does not prove SQL or concurrent transaction semantics. Quint checks generated scenario assertions and bounded traces. Rails replay checks the extracted operation sequence and ordered SQL effect classifications against the sample Rails controller and its SQLite-backed ActiveRecord models.

Veil is installed locally (`quint veil status` reports `ready`). The checked-in scalar abstraction at `rails_example/quint/rails_core.qnt` passes exhaustive Veil model checking and kernel-audited Lean proofs for four invariants, with SMT trust disabled. The history-bearing RSpec model is typechecked and tested, and a mechanically derived projection of its transition state is proved by Veil with SMT trust disabled. The projection excludes observation histories and does not establish a refinement theorem for Rails; see [VEIL_VALIDATION_STATUS.md](VEIL_VALIDATION_STATUS.md) for the exact boundary.

With the Rails bundle installed, run `BUNDLE_GEMFILE=rails_example/Gemfile bundle exec ruby rails_example/test/active_record_request_test.rb` for request boundary coverage, and `BUNDLE_GEMFILE=rails_example/Gemfile bundle exec rspec --require ./rails_example/spec/rails_helper.rb rails_example/spec/leave_approval_spec.rb rails_example/spec/rails_leave_approval_spec.rb` to execute the same scenario inputs as real RSpec examples against the Rails router and ActiveRecord. The RSpec helper compares observed SQL effects with the Lean-generated trace contract. `ruby -w rails_example/test/active_record_authorization_test.rb` checks the ActiveRecord-to-Lean authorization adapter without opening a database; it complements the database-backed request test and does not replace it.
