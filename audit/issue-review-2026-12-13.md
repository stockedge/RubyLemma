# GitHub issue review, 2026-12-13

Base commit `ace67e6f73f80f89caa5959f5ac55b923db31173`. The acceptance goal
is reproducible evidence for each current condition, including independent
runtime comparisons and kernel checks where requested. Issue state alone
provides no such assurance.

The two-page GitHub snapshot at 11:47 UTC contained 118 open and 24 closed
issues after excluding 17 pull requests. The accompanying inventory checks
recorded paths against the Rails ledger using its canonical text hashes.
At the original baseline all 24 closed issues matched their recorded file hashes. This check cannot
detect an omitted dependency or establish that a test proves a claim.

## Recheck after 3e13847 and the synchronization parser update

The refreshed inventory contains 1,154 checkbox conditions, including 494
from #85–159. The 79 issues absent from the Rails ledger have no recorded
verdict here. Recorded statuses describe historical claims only. A changed
condition loses its prior status and evidence links in this report.

After the fixes, #6, #21, #23, #31, #34, #35, #49, #54, #60 and #63 now
reference changed files. #12 has a stale revision. These require re-audit.
No closure follows from the absence of a hash discrepancy.

The backend suite passed 60 tests with 521 assertions and zero skips using
Ruby 4.0.10, Z3 5.1.0, cvc5 1.5.0 and the local Quint CLI. The cvc5 Windows
x86_64 shared release archive had SHA-256
`d30c2bad7da3f31c9ac088567c8b569c0f8891291f52766ddfd61f39bacc8ffa`.
Set CVC5_BIN and Z3_BIN to the actual executables when reproducing.
The sync suite passed 34 tests with 187 assertions and the inventory
suite passed three tests with 22 assertions. These counts cover the
specific tests listed and do not certify every condition in those issues.

## Local review of #64 and #65

The following commands ran on the working tree based on 3e13847, with
Z3_BIN pointing to Z3 5.1.0 and the repository's Quint CLI installed.
All three runs had zero failures, errors and skips.

| Command | Tests | Assertions |
| --- | ---: | ---: |
| `ruby test/policy_expression_lean_test.rb` | 11 | 26 |
| `ruby test/policy_expression_lean_semantics_test.rb --verbose` | 21 | 107 |
| `ruby test/change_authorization_test.rb --verbose` | 15 | 108 |

For #64 both theorem generators now require successful Boolean evaluation
and Lean type checking. Set variables carry an extensional equality lemma
for removing duplicates. Propositional results still assume AtomsOk.
Domain-conditional proofs require the original facts on replay. An error
on both sides can agree as an observation and never establishes a proof of
normal evaluation. The real Quint CLI rejects ill-typed equality and ordering.
The raw Lean and Ruby evaluators instead return false for heterogeneous
equality and an error for heterogeneous ordering.

For #65 the approval check rejects matching author, committer, declared
proposer or runner identities and shared reviewer keys. This depends on
trusted reviewer provisioning and cannot establish the real person behind
unlinked aliases. The check also rejects future issue times and malformed
revocation flags. Independent review and a clean integrated run remain open.
GitHub Actions run 49101955642 did not start due to billing restrictions.

## Replays for #12 and #17

Ruby 3.4.13 ran the full RSpec converter suite with seed 8081, including
the Windows missing-source regression. The [test log](rspec-to-quint-2026-12-13.txt)
records 49 tests and 556 assertions without failures, errors or skips.
The historical ledger command excluded the missing-source test. This replay
does not silently replace that record or approve the new issue revision.

The [transaction replay](transaction-matrix-2026-12-13.json) covers both
branches of the #17 reopening report. Without a DSN the standalone probe
returned exit 1, identified PostgreSQL as blocked and passed SQLite.
With a disposable PostgreSQL 18.7 cluster both engines produced the five
expected scenario classifications. The integration test including Lean and
Quint passed with 16 and 18 assertions respectively. Reproduce with
`ruby tools/check_transaction_matrix.rb` using initdb and pg_ctl on PATH,
QUINT_BIN set to the local Quint executable and the Ruby database gems.
The runner discards the caller's DSN and uses loopback with a fresh password.

## Live gate at 11:47 UTC

The integrated check returned nonzero with 126 diagnostics and zero close
permissions. Its 142 blocked issues include 79 awaiting independent contracts.
The pending import proposals cover 509 conditions in addition to 645 in the
approved catalog. They contain no passing results, approvals or attestations.
Reproduce with `ruby tools/assurance.rb check --refresh --issue-states live.json --json gate.json`.
The refreshed report compares a second GitHub snapshot before permitting
closure. A diagnostic count is not a count of distinct defects.

## Earlier synchronization discrepancies

The live synchronization check reported 82 blockers. Issues #85–159 lack
Rails ledger entries. The exclusions for #55, #56, #57 and #64 refer to
reopened issues. #12 and #17 have changed revisions. #17 is open but
marked resolved in the ledger. The offline check passed against 63 catalog
entries and 645 criteria, with zero issues eligible for closure.

The rebuilt gate matrix failed on #21.G2. The stored old-commit run lacks
Kani and CBMC versions present in the archived matrix. The matrix suite
reported five failures and one error. Re-execute with version capture before
updating the ledger. The importer suite stopped during negative cases when
Lean failed to read Init/WFExtrinsicFix.olean.private. The old-commit replay
was interrupted for disk space. Neither result supports closure.

## Reproduction

Run in a temporary output directory via paths supplied to the CLIs. The
inventory returns nonzero on gaps and never executes issue-supplied commands.

```sh
ruby tools/assurance_sync.rb refresh --snapshot live.json
ruby tools/assurance_sync.rb check --snapshot live.json --json diff.json
ruby tools/issue_evidence_inventory.rb live.json > inventory.json
ruby test/g_gate_matrix_test.rb
ruby tools/run_isolated_repros.rb
lake env lean test/verify_proofs.lean
```

The Lean audit verified 937 user theorems and 5,935 generated lemmas using
only propext, Classical.choice and Quot.sound. With Z3 5.1.0 first on PATH,
the domain synthesis suite passed 53 tests without skips. The dependency
registry, frontend emitter, G4 review, G4 #34 and gate sync suites also
passed. The full test suite and language runtime matrix remain unverified.
GitHub Actions run 49098393334 could not start due to account billing limits.

## Recheck at 12:08:45 UTC

The refreshed snapshot still contains 118 open and 24 closed issues.
The inventory now checks literal Ruby `require_relative` paths recursively.
Dynamic loads remain outside this check. Three entries (E7-6, E10-4 and
E84-1) cite the same sync test and omit three files apiece. The missing
files are assurance_ledger.rb, assurance.rb and proof_carrying.rb under
lib/rails_formal. A new run must bind all three.

Four historical test entries lack execution metadata. The following
observations do not supply trusted attestations for them.

- #5 has two such entries. GitHub run 48170712480 succeeded at
  `57eec5e4026ebe30b7b498c005098ab39f3782c2`. The local verification
  manifest, inventory and sync suites passed together on Ruby 3.4.13.
- #43 has one. The spec views suite had six failures and one skip with
  the default environment. With Z3, cvc5 and Quint configured it passed
  31 tests with 201 assertions and no skips on Ruby 3.4.13.
- #47 has one. The architecture evaluation CLI identifies neutral_apps.json
  as a synthetic fixture. Its output cannot establish measured outcomes.

The run recorder and verifier now reject a Ruby `*_test.rb` input that
exits successfully without a Minitest summary. Standalone CLI commands
can still report exit-code results.

## #47 executed neutral evaluation, 12:22:56 UTC

The synthetic example above remains synthetic. The separate
[executed matrix](../external_evaluations/neutral_matrix/README.md)
was regenerated for six applications on Ruby 4.0.10, RubyCore 0.01,
Lean 4.36.0 and Z3 5.1.0. Initially 19 of 60 authorization vectors
disagreed in the coverage harness because JSON erased symbol types.
The harness now receives typed arguments. Boundary mutants raising
ArgumentError on valid inputs are observable per input. Incomplete
process output aborts measurement. A separate CRuby replay confirmed
the recorded outcomes with 239 assertions. All detected defects were
injected. No general defect-discovery or human-study claim follows.
The changed runner and matrix invalidate old #48 dependency hashes.

## #48 bidirectional demonstration

E48-1 cites the neutral evaluation suite. Its application matrix covers
the #47 experiment and does not establish the Rails demonstration.
The [separate execution report](../external_evaluations/bidirectional_demo/README.md)
records 13 paid-leave, 19 authorization and 9 policy-feature vectors plus
seven precondition checks. Policy features has only one runtime path.
The previous Action Pack script printed ten requests after only nine calls.
It now checks an approval retry and one audit event. Four paired faults
were detected in both Ruby implementations. These results leave human
comprehension unmeasured and do not certify an arbitrary Ruby import.

## #86 December comparison

All 50 language names, ranks and ratings in the stored December observation
matched the [official index](https://www.tiobe.com/tiobe-index/) on December 13.
The original raw HTML digest is historical metadata. This comparison did
not reproduce its bytes. [Issue #160](https://github.com/stockedge/lean-ruby-transpiler/issues/160)
records the proposed change. The refreshed snapshot contains 143 issues
and 1,159 mandatory conditions. The additional five conditions remain open.
The 200 unverified capability cells remain outside the success count.

## #95 four-language differential replay

The [local replay](ml50-policy-95.json) used a clean sparse checkout of
`62f78cb547b2a26d28d7d9eaedf58c85dae5affe` with LF endings. Run
`ruby test/ml50_policy_test.rb --seed 95` and `ruby tools/ml50_policy.rb`
after provisioning the runtimes in the ML50 profiles workflow. The local
`GO_BIN` wrapper forwards version and run to Go 1.22.12 in WSL. Set
`ML50_TSC_JS` to the TypeScript 5.9.3 tsc script when it is outside PATH.

All four native programs matched the Lean decision on all 5,015 pairs.
Changing the approval comparison to strict inequality produced exactly
one mismatch per language at role 1 and amount 500. The runner checks
three named declarations and their axiom dependencies. The Lean theorems
cover every integer pair in the model. The native comparison covers
only the enumerated domain and uses handwritten fixtures. It does not
certify translation through the SDK, exception semantics, version stability
or release provenance. No adapter expansion is authorized by this result.

### #95 SDK replay and language differences

The [second replay](ml50-sdk-policy-95.json) used a clean sparse checkout of
`0e935fe41b3798f39c722a5582c87d581073920a` with LF endings. Use the same
policy commands and `ruby test/ml50_sdk_test.rb --seed 95`. Both test suites
passed (45 tests, 635 assertions, zero skips). On Windows the SDK used
`ML50_PYTHON` for Python 3.12 and `ML50_GO` for Go 1.22.12 in WSL targeting
windows/amd64. Native Go runs used the Linux target through `GO_BIN`.

SDK 1.0.0 parsed and emitted the integer fee expression in each language.
Reprocessing the output preserved both emitted bytes and the canonical LIR
digest. The native harness replaces the two literal input declarations with
the computed price band and rebate. It compares the fee against Lean for
all 2,000 authorized requests per language. The harness supplies these
inputs outside the SDK. The complete authorization and approval branches
still run as handwritten native code.

The same run checked primitive division, overflow and division by zero and
exercised boolean addition. Python returned 2, Ruby raised NoMethodError,
Go rejected mismatched operands and TypeScript reported TS2365. Negative
compiler checks require the expected exit code and diagnostic. Version
checks pin this fixture to SDK 1.0.0, protocol 1, IR 1, LIR 1 and four
specific profiles. These checks do not certify general compatibility,
unrestricted source translation, or a signed release.

### #95 decision expressions and generated theorems

The [expression replay](ml50-decisions-95.json) used a clean sparse checkout
at `cb8f595a9fd1899c527dcbcb1a9dd035c8377a2f` with the same local toolchains.
Run `ruby tools/ml50_policy.rb`. The policy, conformance, native_batch and
profile test suites ran with seed 95 and passed 31 tests and 407 assertions
without skips. This run reused tool caches.

For each of Ruby, Python, Go and TypeScript, four expressions under
`test/fixtures/ml50/decisions` encode authorization, fee, approval and net.
The expression SDK parses, emits and reparses them, checking identical IR
packets and evaluating the packets for every domain input. Both the input
and emitted expressions run natively over all 5,015 pairs per language.
All 40,120 observations agreed with the Lean oracle. The input harness
uses the same explicit domain in each language.

The generated Lean file checks 16 field equalities against `decideRequest`
for arbitrary mathematical integers and proves four counterexamples for
the mutated approval threshold. Reproduce the generated bytes from the
repository root with the selected Python 3.12 interpreter available.

```sh
ruby -r./lib/ml50/decision_roundtrip -e 'c=ML50::DecisionRoundtrip; print "import ML50.Policy\nopen ML50.Policy\n"+c::TARGETS.map{|lang|t=c.new(Dir.pwd,lang);t.theorems+t.counterexample}.join("\n")' > Decisions.lean
lake build ML50.Policy
lake env lean Decisions.lean
```

The projection uses Lean integer division and remainder, including for the
TypeScript expression that subtracts its remainder before dividing by ten.
The proofs cover the projected terms. The source parsers, projection,
native arithmetic and compiler behavior remain trusted or tested over
the enumerated domain. The separate subprocess SDK's LIR replay still
covers only the fee calculation. The release gate remains open.

## #93 locked package inventory, December 14 JST

The [locked inventory replay](ml50-locked-93.json) at `4d9de66` reproduced
the SPDX bytes in a clean sparse checkout. The 41 CI, inventory, release
and evidence tests passed with 233 assertions and no skips. The independent
SPDX 2.3 JSON Schema validation succeeded. Reproduction covered 192 package
records and the source secret scan covered 76 files.

The release license scan exited 1 on both checkouts. Seven declarations
across six packages conflict with the unchanged policy. The archive hashes
matched the RubyGems records or npm lock integrity values. Archive checks
record the license file digests, without deciding which alternative license
terms are acceptable. Reproduce with `ruby scripts/verify_ml50_license_sources.rb`
and `ruby scripts/scan_ml50_licenses.rb`. A passing inventory test cannot
authorize a release with outstanding license findings.
