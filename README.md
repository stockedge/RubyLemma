<div align="center">

# RubyLemma

### Understand your code through verified specifications.

**Recover business rules. Reveal ambiguity. Verify behavior.**

Ruby · Rails · RSpec · Lean 4 · Quint

[Quick Start](#quick-start) · [Examples](#examples) · [How it works](#how-it-works) · [Verification scope](#verification-scope) · [日本語](README.ja.md)

</div>

---

## At a glance (start here)

- **Target users:** Ruby/Rails developers, maintainers, and reviewers evaluating specification-guided understanding of existing applications.
- **Run the offline demo:** no external API key or network is required.
  ```bash
  ruby tools/run_spec_only_demo.rb
  ```
- **Output example (captured from the command above):**
  ```text
  DEMO_Q1=answerable_from_spec(true) Q2=unsupported Q3={"base" => true, "head" => false, "changed" => true} Q4=underspecified Q5=evidence_stale/impl_violates_approved_spec
  ARM=guaranteed_spec_only_source_blocked ACC=1.0 ERR=0.0 ANS=30/50 LINES=0
  ```
- **Proof scope:** the offline demo replays saved candidates on an internal neutral fixture and checks deterministic answerability behavior (allow, out-of-scope refusal, PR diff, underspecified clarification, and stale evidence after an implementation change). Lean proof scope is limited to the stated formal models and assumptions.
- **Boundaries / non-claims:** this demo is **saved candidate replay, not real AI inference**. It uses no external API key and does not claim general human understanding-debt reduction. Live real-AI comparison, external unseen Rails apps, and human evaluation are `not_run`/`blocked`; line reduction is modeled, not measured (`measured=false`).
- **Reproduce and inspect:** rerun `ruby tools/run_spec_only_demo.rb`, then inspect `rails_formal/evidence/work8_end_to_end_demo.json`, `rails_formal/evidence/work8_understanding_50q_report.json`, and `rails_formal/evidence/g4_offline_demo_transcript.json`. Local release-prep checks are reproducible with `ruby tools/gap_50_release_gate.rb release-readiness --output rails_formal/evidence/g4_release_readiness.json`.

---

## What if you could understand a million lines of code by reading a thousand lines of specifications?

Modern software is growing faster than humans can understand it.

Business rules are scattered across models, controllers, callbacks, database constraints, and thousands of tests. AI-assisted development accelerates code generation, increasing the importance of understanding what the resulting software actually does.

**RubyLemma helps recover the specifications hidden in existing software.**

It explores how to extract general properties from Ruby tests, identify ambiguous requirements, and verify selected properties using Lean 4 and executable checks.

> **Yomi (読み)** means *reading* in Japanese.
> RubyLemma helps you read software through its specifications.

🚧 **Research preview** — Verification coverage depends on supported language constructs, models, and explicit assumptions.

## Why RubyLemma?

| Question | How RubyLemma helps |
|---|---|
| What business rules does this application implement? | Extract candidate specifications from existing tests |
| Do my tests uniquely determine the intended behavior? | Find competing specifications and distinguishing inputs |
| Does this implementation satisfy its specification? | Check supported models and replay concrete executions |
| Will this refactoring change behavior? | Compare supported properties and verification evidence |
| Can I answer this question without reading the implementation? | Report what the available specification establishes |
| What remains unknown? | Explicitly report unsupported and underspecified behavior |

## Examples

### Four passing tests. Two different prices.

Consider the following RSpec examples.

```ruby
expect(discount(1000, 10)).to eq(900)
expect(discount(2000, 20)).to eq(1600)
expect(discount(5000, 50)).to eq(2500)
expect(discount(1000,  0)).to eq(1000)
```

What should a customer pay after a 10% discount on ¥101?

Two possible specifications satisfy all four examples.

```ruby
# Specification A — Round down the final price
price * (100 - rate) / 100

# Specification B — Round down the discount
price - price * rate / 100
```

| Price | Discount | Specification A | Specification B |
|---:|---:|---:|---:|
| ¥1,000 | 10% | ¥900 | ¥900 |
| ¥2,000 | 20% | ¥1,600 | ¥1,600 |
| ¥5,000 | 50% | ¥2,500 | ¥2,500 |
| ¥1,000 | 0% | ¥1,000 | ¥1,000 |
| **¥101** | **10%** | **¥90** | **¥91** |

**All four original tests agree. The specifications disagree.**

RubyLemma's example workflow demonstrates how to expose this ambiguity and identify an input that distinguishes the competing rules.

For boolean policy candidates, `tools/version_space_cegis.rb` can run a bounded witness-to-runtime feedback loop. It asks Z3 for a verified distinguishing input, executes the selected trusted Ruby method in an isolated subprocess, adds only the returned boolean as an observation, and resynthesizes. The report keeps candidate-space scope, source/input digests, runtime result hashes, and stop reasons. Opaque database constraints, assumptions, unsupported witness types, missing Z3, and budget exhaustion do not count as convergence. For example, `ruby tools/version_space_cegis.rb --allow-execution --spec test/fixtures/version_space/admin_policy.json --impl-file test/fixtures/version_space/admin_policy.rb --class AdminPolicy --method allowed?` discovers `admin=true, active=false` and removes the conjunction candidate based on the executed method result. A unique survivor remains a hypothesis over the supplied candidate set; the loop never approves a business norm.

Rails applications can opt into a real ActiveRecord witness check by adding a `witness_adapter` block to the spec and passing `--rails-root APP`. The adapter boots the app against a disposable SQLite database, applies `db/schema.rb`, creates the mapped record, and runs the oracle in that same process and database. Validation and database constraint rejections stop the loop as unrealizable witnesses; free-text constraints and assumptions without a structured schema binding stop as unknown. This checks only the supplied model, schema, candidate set, and runtime call; it does not infer or approve application-wide business rules.

To keep that request with the versioned unified specification, place the candidate rows, expressions, runtime arguments, and `witness_adapter` under its optional `runtime_validation` field, then run `ruby tools/spec_workflow.rb replay --allow-execution --spec SPEC.json --rails-root APP --impl-file FILE --class CLASS --method METHOD --state STATE.json`. The workflow validates and hashes the unified spec before execution, then records runtime evidence and implementation/spec freshness digests in the resumable state. The report says `semantic_binding: not_established`: no proof maps every unified-spec requirement to the embedded runtime request. Runtime results do not change the spec's approval or proof status.

The remaining decision belongs to the business owner.

### Understand an approval policy without opening the implementation

Given a verified specification within its declared scope,

```text
0 ≤ amount ≤ 100,000 JPY
```

the following questions can be evaluated.

| Question | Answer |
|---|---|
| Is ¥50,000 approved? | ✅ Yes |
| Is ¥100,000 approved? | ✅ Yes |
| Is ¥100,001 approved? | ❌ No |
| Is a notification sent after approval? | ⚠️ Unknown |
| Would changing `≤` to `<` affect behavior? | ⚠️ Yes, at ¥100,000 |

A useful specification also tells you which questions it cannot answer.

## How it works

```mermaid
flowchart TD
    A[Existing Ruby and Rails applications] --> B[RSpec and Minitest]
    B --> C[Extract expectations]
    C --> D[Generate candidate specifications]
    D --> E[Lean proof obligations]
    D --> F[Search for distinguishing inputs]
    E --> G[Specification review]
    F --> G
    G --> H[Check implementation correspondence]
    H --> I[Lean proofs]
    H --> J[Ruby and Rails replay]
    H --> K[Quint state exploration]
    I --> L[Specification and evidence]
    J --> L
    K --> L
    L --> M[Understand behavior]
    L --> N[Detect discrepancies]
    L --> O[Review changes]
```

## Quick Start

After setting up the repository dependencies, run the included demonstration.

```bash
ruby tools/run_spec_only_demo.rb
```

Inspect the generated evidence.

```text
rails_formal/evidence/
├── work8_end_to_end_demo.json
└── work8_understanding_50q_report.json
```

Explore the specification workflow.

```bash
ruby tools/spec_workflow.rb --help
```

The full command reference — supported test shapes, candidate families,
replay behavior, and their exact limits — lives in
[docs/reference.md](docs/reference.md).

## Verification scope

RubyLemma distinguishes several kinds of evidence.

| Evidence | What it establishes |
|---|---|
| 🟢 Formal proof | A Lean theorem holds within its stated model and assumptions |
| 🔵 Runtime replay | Observed behavior matched expectations for specific executions |
| 🟡 Candidate specification | A hypothesized rule requires further validation |
| 🟠 Ambiguous | Multiple candidate rules remain consistent with existing evidence |
| 🔴 Counterexample | A concrete input demonstrates a discrepancy |
| ⚪ Unknown | Available evidence is insufficient |

A proof that a specification explains existing tests does not establish that the specification captures the intended business requirements.

A proof about a formal model also requires a justified connection to the actual implementation before its conclusions can be applied to that implementation.

The detailed technical reference for the underlying Lean → Ruby transpiler, its proof scope, and its limits is preserved in [docs/internals/ruby_lemma.md](docs/internals/ruby_lemma.md). The repository layout is described in [docs/STRUCTURE.md](docs/STRUCTURE.md).

## Technology

| Component | Responsibility |
|---|---|
| Ruby | Parsing, extraction, execution and testing |
| Rails / ActiveRecord | Application-level replay |
| Lean 4 | Formal specifications and proofs |
| Quint | State-transition modeling and exploration |
| AI-assisted generation | Candidate discovery and explanation |

## Project status

| Capability | Status |
|---|---|
| Restricted Lean → Ruby compilation | Partial; Core → Ruby AST theorem only, with LCNF refinement, printer, and CRuby semantics unproved |
| RSpec expectation extraction | Experimental |
| Minitest extraction | Experimental |
| Specification candidate generation | Experimental; runtime gates cover supported extractor subsets |
| Specification ambiguity detection | Partial; Lean proves all-integer equivalence for supported interval/congruence predicates; generated candidate sets remain bounded |
| Specification-only question answering | Experimental; typed query and digest-bound evidence subset |
| Rails and ActiveRecord replay | Limited scenarios |
| Arbitrary Rails application verification | Research |
| Fully automated business-rule recovery | Research |

These labels stay in place after the current subset checks. A restricted Lean model preserves the expected literal, polarity, and argument of a Boolean `eq` expectation, records integer membership, symbol equality, table-driven symbol samples, unless symbol observations, multi-member include, Hash key include, Hash pair include, array symbol include, have_attributes, integer be_within, integer percent-within, Ruby truthiness, be_nil, integer change-by, integer change-from-to, integer eq compounds, integer odd/even, integer positive/zero, integer kind, all-odd collections, odd-even contain_exactly, yield-no-args, integer and finite-float between, integer range cover, integer greater-than, symbol Hash keys, Hash values, array size attributes, integer `be ==`, exact instance class, kind-class, thrown-symbol, yield-control, yield-once, yield-twice, yield-at-least, yield-at-most, yield-exactly, include-odd, attribute-eq, yielded-args, stdout, stderr, raise-message, integer change-at-least, integer change-at-most, integer change-to, integer change-from, exclusive integer between, class-name, prefix, empty, restricted substring-match, unordered collection-count contracts, and `be ==` as equality, and collection candidate generation keeps order unspecified unless an equality assertion pins it, and an independent Prism parse plus CRuby call is compared with the extractor. That is not a proof that Prism extraction is faithful to CRuby or RSpec. Extraction faithfulness, arbitrary Rails verification and approved business-rule recovery remain unproved. Incomplete, unsupported and unknown results are not treated as success.

For candidate ambiguity, the supported integer predicate grammar (unbounded or bounded intervals intersected with one residue class) is compared over every `Int`, and Lean checks each pairwise equivalence or concrete disagreement witness. Unsupported predicate shapes remain `unknown`; this does not establish that the bounded candidate generator includes every possible business rule.

Recent verified subset increments (W143–W171) are recorded in the ledger without changing the conservative status labels above. These include recursive call-arity soundness and `compileExpr_preserves_callsValid` in the Lean frontend, `PureExpr`/`PureCond`/`PureLet` printer round-trips and `evalCore`/`evalRuby`/`execStraight` scalar/conditional bridges (limited to `PureExpr`/`PureCond`/`PureLet`; `LeanRuby.Emit.printExpr` remains `partial`/opaque), LCNF constructor-lowering theorems and PC-indexed YARV control-flow refinement, strict 1-to-1 per-event `MinitestEvidenceVerifier` trace re-binding with `assert_raises`/`assert_same`/`assert_includes`/`within`/`change_by`/`respond_to`/`have_attributes` extraction-faithfulness theorems, universal string-predicate and string-length/enum-membership ambiguity checks (`all_strings_lean_checked`) with bounded candidate sets, typed `Bool`/`String`/`str_length` contract graphs with node evidence bindings, DFS cycle detection, and `ask --model-report` source-root provenance validation, and ActiveRecord `allow_nil`/`other_than` numericality, ASCII-only normalization, `dependent: :destroy`/`:restrict_with_error`/`:nullify`/`:delete_all` deletion replay, length/inclusion validation theorems, and a non-normative `capability_boundary_summary`. W155–W160 add the PR #286 `origin/main` sync preserving its extras-allowed literal include families and prior proofs/verifiers/docs, `LeanRuntime` arithmetic/guard laws plus array YARV ops and `Lower` call/ctor/bool-cases semantics, `or`/`not` string ambiguity equivalences with `SpecCandidateGenerator` ambiguity dispatch, independent evidence-verifier-backed contract graph bindings, ActiveRecord `dependent: :restrict_with_exception` and `has_one` deletion probes plus human review bundle export (`export_review_bundle`), and `spec_workflow --verify-evidence-integrity`. W162–W171 add tail-loop/trampoline and `Option`/`List`/`String` runtime-guard and cases-lowering proofs, a restricted Prism AST extraction soundness model with 1-to-1 RSpec trace claim uniqueness, `SpecAnswerabilityGate` zero-hallucination, sequential-elimination, witness-narrowing, and contradictory-gate proofs, `eqConst`/length/absorption string ambiguity proofs with a dedicated test suite, anchored exact format/`has_one :restrict_with_exception`/exclusion ActiveRecord replay, repo-root-confined and `source_sha256`-bound `model_replay` contract graph verification, Ed25519 human `review-bundle` export/verify/`--diff` and capability maturity auditing, RubyLemma `origin/main` syncs (PRs #287–#303) with `Rails.Gen01`/`Rails.Gen04` proof-audit integration, and Windows raw-byte `source_digest` and observer TracePoint portability. LCNF lowering refinement, the full Ruby printer beyond `PureExpr`/`PureCond`/`PureLet`, CRuby C VM internals, arbitrary Rails application verification, and autonomous normative business-rule approval remain unproved; unsupported shapes remain `unknown` or `unsupported`.

## Contributing

We welcome contributions from Ruby developers, Rails maintainers, formal methods researchers, and anyone interested in making software easier to understand.

Particularly valuable contributions include:

- Real-world examples of ambiguous specifications
- Unsupported RSpec patterns
- Minimal reproducible counterexamples
- Additional Lean proofs
- Independent evaluations on existing Rails applications

See [CONTRIBUTING.md](CONTRIBUTING.md).

## License

[MIT](LICENSE)
